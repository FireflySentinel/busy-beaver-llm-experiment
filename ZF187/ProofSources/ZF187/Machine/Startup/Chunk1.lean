module
public import ZF187.Machine.Startup.Checkpoints

namespace M187.Startup

set_option maxRecDepth 40000 in
set_option maxHeartbeats 64000000 in
public theorem chunk1 : packedRun 7954 (0,0,0) = some checkpoint1 := by
  decide +kernel

end M187.Startup
