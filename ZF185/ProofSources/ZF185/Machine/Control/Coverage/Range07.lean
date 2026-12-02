module
public import ZF185.Machine.Control.Checks
public import ZF185.Machine.FiniteChecks

namespace M185.Control
open M185.FiniteChecks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
public theorem aligned07 : block check 1792 256 = true :=
  check_block check 1792 256

end M185.Control
