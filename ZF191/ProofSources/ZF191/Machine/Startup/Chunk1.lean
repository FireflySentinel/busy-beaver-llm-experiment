module
public import ZF191.Machine.Startup.Checkpoints

namespace M191.Startup

set_option maxRecDepth 40000 in
set_option maxHeartbeats 64000000 in
public theorem chunk1 : packedRun 7951 (0,0,0) = some checkpoint1 := by
  decide +kernel

end M191.Startup
