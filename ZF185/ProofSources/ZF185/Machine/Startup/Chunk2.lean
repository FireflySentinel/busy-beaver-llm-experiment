module
public import ZF185.Machine.Startup.Checkpoints

namespace M185.Startup

set_option maxRecDepth 40000 in
set_option maxHeartbeats 64000000 in
public theorem chunk2 : packedRun 8395 checkpoint1 = some checkpoint2 := by
  decide +kernel

end M185.Startup
