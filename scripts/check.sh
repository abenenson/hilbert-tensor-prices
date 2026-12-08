#!/usr/bin/env bash
set -euo pipefail
library=$(cd -- "$(dirname -- "$0")/.." && pwd)
all_fields=false
if [[ ${1:-} == --all-fields ]]; then
  all_fields=true
  shift
fi
cd -- "${1:-$library}"
flags=(-DautoImplicit=false -DwarningAsError=true -Dweak.linter.mathlibStandardSet=true)

targets=(HilbertTensorPrices HilbertTensorPrices.Examples.HilbertPriceClient
  HilbertTensorPrices.Examples.HilbertAllLawsClient HilbertTensorPrices.Examples.L2Configuration)
if "$all_fields"; then
  lake build OAI.Hierarchy.PrimeFlats OAI.Hierarchy.PaperBounds
  lake env lean "${flags[@]}" "$library/scripts/VerifyFlats.lean"
  targets+=(HilbertTensorPrices.Examples.L2)
fi
lake build "${targets[@]}"
if "$all_fields"; then
  {
    echo 'import HilbertTensorPrices.Examples.L2'
    cat "$library/scripts/Verify.lean"
    echo 'set_option linter.hashCommand false'
    echo '#print axioms HilbertTensorPrices.exists_hilbert_prices'
    echo '#print axioms HilbertTensorPrices.Examples.exists_l2_showcase'
  } | lake env lean "${flags[@]}" --stdin
  lake env lean "${flags[@]}" "$library/examples/consumer/AllFieldsConsumer.lean"
else
  lake env lean "${flags[@]}" "$library/scripts/Verify.lean"
fi
lake env lean "${flags[@]}" "$library/examples/consumer/Consumer.lean"
