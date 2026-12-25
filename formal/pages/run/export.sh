#!/bin/bash
# What a proof checker reads and what the browser's page is made of, in one file: out/pages.export has the pages, the theorems, and all that they rest on.
# EXPORTER is lean4export, built with the version of Lean in lean-toolchain.
set -euo pipefail
cd "$(dirname "$0")/.."; mkdir -p out
lake build
lake env "${EXPORTER:?}" Cheat -- Money.page Cheat.page Money.money Money.amount Page.draw Page.Page.Now.doc Page.Page.does \
  Page.only_as_it_said Page.apart Page.facts_true Page.clicks Page.inputs Money.enough Money.paid_as_typed > out/pages.export
