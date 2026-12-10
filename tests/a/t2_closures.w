%/include ../../wlib/wombat.wh

# Minimal test 2: closures ($in / $, $out), piping |, combine +, fallback ~
`label = { String => String :
  $ | (
    { : $in = "a" ; $out = "alpha" }
  + { : $in = "b" ; $out = "beta" }
  ~ { : "other" }
  )
};
label "b"
