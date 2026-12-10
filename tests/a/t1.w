%/include ../../wlib/wombat.wh

# Minimal test 1: $builtin.String and .fromConstant
`s1 : String = "hello";
`s2 = String.fromConstant " world";
`greeting : String = s1 + s2;
greeting
