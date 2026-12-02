module
public import ZF185.Machine.Decoder.Sites

open M185.Sites M185.FiniteChecks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
public theorem M185.Sites.checked13 : blockCheck 3328 65 = true :=
  check_block siteCheck 3328 65
