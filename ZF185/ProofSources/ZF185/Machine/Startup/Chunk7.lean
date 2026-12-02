module
public import ZF185.Machine.Startup.Checkpoints

namespace M185.Startup

set_option maxRecDepth 40000 in
set_option maxHeartbeats 64000000 in
public theorem chunk7 : packedRun 8394 checkpoint6 = some checkpoint7 := by
  decide +kernel

end M185.Startup
