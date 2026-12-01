module
public import ZF187.Machine.Control.Checks
public import ZF187.Machine.FiniteChecks

namespace M187.Control
open M187.FiniteChecks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
public theorem aligned17 : block check 4352 11 = true :=
  check_block check 4352 11

end M187.Control
