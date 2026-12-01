module
public import ZF191.Machine.Decoder.Sites

open M191.Sites M191.FiniteChecks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
public theorem M191.Sites.checked10 : blockCheck 2560 256 = true :=
  check_block siteCheck 2560 256
