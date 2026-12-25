#!/bin/bash
# What a proof checker reads and what the page is made of, in one file: out/pages.export has the pages, the theorems, and all that they rest on.
set -euo pipefail
cd "$(dirname "$0")/.."; mkdir -p out
lake build --wfail
lake env leanexport Cheat OnLedger -- Money.page Cheat.page Money.amount Money.typed Page.draw Page.Page.begins Page.Page.Now.told Page.Page.Now.doc Money.Device.does \
  Money.from_press_to_ledger Money.does_just_that Money.or_nothing Money.one_of_that_name Money.paid_as_typed \
  Page.no_second Page.apart Page.facts_true Page.became_true Page.clicks Page.inputs > out/pages.export
