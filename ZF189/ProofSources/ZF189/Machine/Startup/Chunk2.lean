module
public import ZF189.Machine.Startup.Checkpoints

namespace M189.Startup

set_option maxRecDepth 40000 in
set_option maxHeartbeats 64000000 in
public theorem chunk2 : packedRun 7951 checkpoint1 = some checkpoint2 := by
  decide +kernel

end M189.Startup
