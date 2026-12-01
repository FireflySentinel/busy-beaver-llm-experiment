module
public import ZF189.Machine.Control.Checks
public import ZF189.Machine.FiniteChecks

namespace M189.Control
open M189.FiniteChecks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
public theorem aligned06 : block check 1536 256 = true :=
  check_block check 1536 256

end M189.Control
