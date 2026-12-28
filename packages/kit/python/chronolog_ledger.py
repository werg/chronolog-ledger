"""What a Python program in a Chronolog OS needs of a ledger: what an account has, asking a person for a
payment, and whether that payment was made. A program has no key. It asks; the person sees the ledger's
own review of the payment and signs it, or doesn't.

    import chronolog_ledger as ledger
    bank = ledger.Ledger(log_id)                          # the log's id as hex; the ledger stands at 'ledger'
    asked = bank.ask(to=shop, asset=euro, amount=250)     # in the asset's smallest unit
    ...                                                   # in a later run, once somebody answered
    if bank.paid(request_id) == 'paid': ...

Ids are 64 characters of hex. The program is shown rows of the ledger that its signers signed, if whoever
runs it allows that (`shows: ['ledger']`): the first time it asks for one it ends and is started again.
Nothing beside the standard library and the OS's `chronolog` is needed.
"""
import hashlib

import chronolog

KIND = 'ledger.pay'
_PERIOD_MINUTES = 32 * 24 * 60
# How a path says that an amount stands there, and a table of amounts (docs/BATCH_PROGRAMS.md of Chronolog)
_AMOUNT, _AMOUNTS = 4, 5


def _id(value, what):
    if not isinstance(value, str) or len(value) != 64 or value.strip('0123456789abcdef'):
        raise ValueError(f'{what} is not an id')
    return bytes.fromhex(value)


def _cbor(value):
    """Chronolog's canonical CBOR of what a payment is made of."""
    def head(major, n):
        for code, size in ((None, 0), (24, 1), (25, 2), (26, 4), (27, 8)):
            if code is None and n < 24:
                return bytes([major << 5 | n])
            if code is not None and n < 1 << 8 * size:
                return bytes([major << 5 | code]) + n.to_bytes(size, 'big')
        raise ValueError('too large')
    if value is None:
        return b'\xf6'
    if isinstance(value, bool):
        return b'\xf5' if value else b'\xf4'
    if isinstance(value, int):
        return head(0, value)
    if isinstance(value, bytes):
        return head(2, len(value)) + value
    if isinstance(value, str):
        text = value.encode()
        return head(3, len(text)) + text
    if isinstance(value, list):
        return head(4, len(value)) + b''.join(map(_cbor, value))
    entries = sorted(((_cbor(k), _cbor(v)) for k, v in value.items()), key=lambda e: (len(e[0]), e[0]))
    return head(5, len(entries)) + b''.join(k + v for k, v in entries)


def _sha256(data):
    return hashlib.sha256(data).digest()


def payment_id(log_id, domain, payer, body, once):
    """The id (hex) of the one transaction that pays the request with this `body` and `once` out of `payer`'s account."""
    if not isinstance(body, dict) or set(body) != {'to', 'asset', 'amount'}:
        raise ValueError('not a payment')
    amount = body['amount']
    if not isinstance(amount, str) or not amount.isascii() or not amount.isdigit() or amount[0] == '0' or int(amount) >> 128:
        raise ValueError('not an amount')
    payer, asset, once = _id(payer, 'payer'), _id(body['asset'], 'asset'), _id(once, 'once')
    until = int.from_bytes(once[:4], 'big')
    deal = {
        'asks': [], 'once': {'at': payer, 'id': once}, 'logId': _id(log_id, 'log_id'), 'domainId': domain,
        'validFromMs': None, 'validUntilMs': None if until == 0xffffffff else until * 60_000, 'signers': [payer],
        'rows': [{'kind': 'balance', 'owner': payer, 'resourceId': asset}],
        'takes': [{'row': 0, 'amount': int(amount).to_bytes(32, 'big'), 'by': payer,
                   'to': {'kind': 'one', 'principalId': _id(body['to'], 'to')}, 'laid': None, 'owed': False}],
        'wants': [], 'shows': 0, 'statements': [], 'definitions': [],
    }
    # What the ledger's rules decide themselves, beside its money book: nothing here
    own = {'book': False, 'rules': None, 'freezes': [], 'holders': []}
    return _sha256(b'chronolog-ledger/tx/v3' + _sha256(_cbor(deal)) + _sha256(_cbor(own))).hex()


def _tree(domain, account):
    """The topic of an account in the state of the log whose ledger stands at `domain`: its money book keeps it."""
    return ['tree'] + [part for part in domain.split('/') if part] + ['book', 'account', account.hex(), '']


def balance_path(domain, account, asset):
    """Where the ledger at `domain` says what an account has free of an asset."""
    return _tree(domain, _id(account, 'account')) + [[_AMOUNTS, 'balances'], [_AMOUNT, _id(asset, 'asset')]]


def paid_path(domain, payer, once):
    """Where the ledger at `domain` says which transaction was carried out under `once` for `payer`."""
    once = _id(once, 'once')
    until = int.from_bytes(once[:4], 'big')
    account = _tree(domain, _id(payer, 'payer'))
    # Those with a time have tables of their own, which the ledger empties once they are long over
    return account + ['marks' if until == 0xffffffff else 'marks/odd' if until // _PERIOD_MINUTES % 2 else 'marks/even', b'\0' + once]


def _bytes(value):
    return None if value is None else bytes.fromhex(value)  # as rows of another domain have them


class Ledger:
    def __init__(self, log_id, domain='ledger', requests='requests'):
        self.log_id, self.domain, self.requests = _id(log_id, 'log_id').hex(), domain, requests

    def balance(self, account, asset):
        """What the account had free of the asset, in its smallest unit, when the ledger's signers last signed."""
        return chronolog.shown(self.domain, *balance_path(self.domain, account, asset)) or 0

    def ask(self, to, asset, amount):
        """Leave a request for a payment, for a person to answer. It applies when the program ends well. `request` finds it."""
        body = {'to': _id(to, 'to').hex(), 'asset': _id(asset, 'asset').hex(), 'amount': str(int(amount))}
        payment_id(self.log_id, self.domain, '00' * 32, body, 'ff' * 32)
        chronolog.topic_write(self.requests, 'request', {'kind': KIND, 'body': body})
        return body

    def paid(self, request_id, payer=None):
        """'paid' if just what the request asks for was paid under its id, out of the account of `payer` (default: whoever
        answered says which). 'open': not so far. 'declined': the person said no. 'other': something else was done under that id, so it is never paid."""
        request = chronolog.query(self.requests, {'query': 'get', 'arguments': {'id': request_id}})
        if request is None or request['kind'] != KIND:
            raise KeyError(request_id)
        if payer is None:
            if request['status'] != 'sent':
                return request['status']
            payer = (request['answer']['note'] or {}).get('from')
        row = _bytes(chronolog.shown(self.domain, *paid_path(self.domain, payer, request['once'])))
        if row is None:
            return 'open'
        return 'paid' if row == _cbor({'txId': bytes.fromhex(payment_id(self.log_id, self.domain, payer, request['body'], request['once']))}) else 'other'
