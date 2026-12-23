import ChronologLedger.Kernel

namespace Oracle.Contracts
open ChronologLedger
def command (_ : List (String × Option ByteArray)) : Result (List String) := .error "invalid_command"
end Oracle.Contracts
