module
public import ZF189.Machine.Decoder.Sites

open M189.Sites M189.FiniteChecks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
public theorem M189.Sites.checked13 : blockCheck 3328 67 = true :=
  check_block siteCheck 3328 67
