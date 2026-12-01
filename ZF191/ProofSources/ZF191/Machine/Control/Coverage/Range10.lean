module
public import ZF191.Machine.Control.Checks
public import ZF191.Machine.FiniteChecks

namespace M191.Control
open M191.FiniteChecks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
public theorem aligned10 : block check 2560 256 = true :=
  check_block check 2560 256

end M191.Control
