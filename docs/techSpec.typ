= Wombat4

This latest design of wombat is, even more than its predecessors, inspired 
by great programming languages of the past.
- Like Algol68 (and every Assembly language), identifiers stand for constants.
 That constant might be an Assignable (Robert Harper terminology), and hence
 effectively a memory address. In honour of Algol68 we sometimes use backward
 words for closing brackets (do-od, if-fi).
- In Python everything is a class. Wombat Structures are the nearest thing to
 classes, and every Type is a Structure, or is defined by a unique specification
 structure.
- In Simula67 a class is formed by an interrupted bit of code that is left with
 its innards accessible. Structures work the same. In wombat there is a 1-1
 correspondence between Types and the constraints imposed by an expression.
 So the innards of a Structure are just an expression, but the identifiers
 defined are then accessible externally through matching atoms.
- Wombat has proposition types. This derives from the Curry-Howard correspondence,
 but only `Prop` types, with 0 or 1 value, are used for propositions. These use
 mathematical style operators, so `A implies% B` has a matching `A=>>B` function
 type and conversions both ways are available. Proposition related operators
 are usually indicated with a trailing `%`. Proposition types are used to include
 the laws for types in their defining structure.
- User defined operators are inspired by Agda, but are more general and a bit
 trickier to use.

The extra that wombat adds is to place the types in an order lattice that is
 intended to closely follow the inclusion hierarchy of sets. The type system
 closely follows the way sets are used in Mathematics (and in TLA+), where
 sets are not intended to be arbitrary but to be characterised completely by
 the properties specified at their definition. This hierarchy also provides the software
 structures commonly provided by interfaces or traits or typeclasses.

First a philosophical point. There are no actual infinite things. There are 
 unlimited things, and we conveniently act as if they all exist, but unlimited
 things are built from algorithms acting on finite things. Propositions that
 apply to unlimited things are the interesting sort, and that means proving
 things about code.

== A note on syntax

Identifiers are alphanumeric plus "`_`", starting with a non-digit, with an optional 
`%` (by convention for things related to `Prop`s) or `?` (related to boolean), followed by 0 or 
more primes (aka single quotes "`'`"). Some types have constants (decimal numbers, 
strings). An `Atom` constant is a dot ("`.`") followed by an identifier. Other 
sequences of characters, plus identifiers can be suboperators: An identifier can be 
prefixed by a backtick ("``` ` ```") to say that this is a new identifier and with
a double backtick to say this is a new free identifier (explained later). A sequence
of backticks always breaks on its left, and a sequence of primes on its right.
Identifiers and sequences of other characters can be suboperators which are
separators in an operator (for example in the if-then-else operator, `if`, `then`
and `else` are called "suboperators").

== Types and Structures

A structure has the form `< optional-parent : expression >`. The value of the expression is ignored,
and we can end the expression with a semicolon to indicate that there is no useful
value produced. We can define basic mathematical structures:
```
`Magma = < : `T:Type; `op:T*T=>>T; >;
`Semigroup = 
  < Magma : `assoc : ∀%{T`x*T`y*T`z=>>Prop: op(x,op(y,z)) =% op(op(x,y),z) };  >;
```
Inside the structure definitions: `T`, `op` and `assoc` are just identifiers
constrained by their types. Outside they are properties defined by their
corresponding atoms: `.T`, `.op` and `.assoc`, So if we have an `S:Semigroup`
then we can access its `op` property as `S.op`.

A value of type `Semigroup` has an `assoc` property value. But since it is a
`Prop` type it has in this case one value, and hence takes up 0 bits. It just
constrains the other properties. There is information in `assoc`'s type. and that can be
accessed, but it will vary as to how much of a `Prop`s (or other `Type`s) data
needs to carried around at run time.

We can constrain things more explicitly.
```
`NatMagma = < Magma : T = Nat; > # some binary op on Nat
```
Even if we constrain everything it is still a type (with one value):
```
`NatAddMagmaType = < Magma: T = Nat; op = addNat; >
```
Which is why we often need the `@` operator which returns the value of a type 
with only one (which we also frequently need for the values of `Prop` types):
```
`NatAddMagma = @ NatAddMagmaType
```
We will soon need equivalence and equality.
```
`Relation (``X:Type, ``Y:Type) = < : `Rel%:X*Y<=>>Prop; >;
`Equivalence ``T:Type = < Relation(T,T) :
    `refl% : ∀%{T`x=>>Prop: Rel%(x,x)};
    `sym% : ∀%{T`x*T`y=>>Prop:  Rel%(x,y) Implies% Rel%(y,x)};
    `trans% : ∀%{T`x*T`y*T`z=>>Prop: (Rel%(x,y) And% Rel%(y,z)) Implies% Rel%(x,z)};
>;
`Equality:Type`T=>>Equivalence(T) = $builtin.Equality;
`Eq%(``T:Type) = Equality(T).Rel% ;
```
=== Quotient types

quotients are common in math. However quotients don't preserve properties
(e.g a group with a quotient loses algebraic structure).
```
`QuotientType: (Type`T*Equivalence(T))<=>>Type = $builtin.QuotientType;
```
has values being Set(T) with T values in a given set being all equivalent
to each other, and not equvalent to any other values. 
This can be used as the implementation type of a NewType.

Types are defined by a structure that uniquely characterises it.
Uniqueness means that if there are 2 implementations then there is 
a one to one correspondence between them and exactly
one way to create it.

Structure types are automatically created as needed. The property of the type 
is `.ids` which is a collection of name-value pairs giving the types of the
exposed identifiers. The `.$restriction` property has any additional
restrictions -- restrictions at the individual ids are in their type.

Other types are defined by structure type that is unique, in the sense that if 
you have two values of that structure type then there is an isomorphism
between them:
```
NewTypeData = < :
    `Spec : Type`Implementation =>> StructureType;
    `Unique : Spec`s1*Spec`s2=>>Isomorphism%(s1,s2)'
> = $builtin.NewTypeData;
# note we use Nat for the implementation in the following structure -
# we don't use any properties thereof.
`NatSpec = Type`Implementation =>> < : 
    `Nat=Implementation;
    `zero:Nat;
    `succ:Nat<=>>Nat; # TEmbed, backwards fails for zero.
    `succNotZero:∀%{Nat`n=>>Prop: Neq%(Nat)(succ n,zero)};
    `induct:∀%{(Nat=>>Prop)`p=>>Prop:
          (p(zero) And% ∀%{Nat`n=>>Prop: p(n) Implies% p(succ n)})
          Implies% ∀%{Nat`n=>>Prop: p(n)} };
>;
# $TBS returns a witness, like "sorry" in Lean.
`Nat = NewType @< NewTypeData : Spec = NatSpec; Unique = $TBS>;
```

We don't guarantee that the type exists in wombat's necessarily 
computable world. It is permitted that only computable values of
the type can be constructed in the implementations.

A type can be primitive, in which case the defining properties
of the type are axioms. Primitive types, and functions returning
primitive types, are identified by an atom name in the `$builtin`
namespace.

Alternatively, as we've seen, a type has an implementation.
The easy way to define the Rationals is to start with a tuple
of an integer and a Nat greater than 0, with GCD 1. But the
alternative is to (a) start with all pairs of an integer and
a Nat greater than 0, and then (b) define the equivalence relation
by a/b = c/d if and only if a*d = b*c. To create the equivalence 
relation structure we have to prove the laws. The properties of 
the Rationals are the numerator and denominator, found by
dividing the top and bottom by their GCD. So we have to prove
that all elements in the same equivalence class have the same
properties.

We might then define the Reals as convergent sequences of Rationals,
quotenting by the rule that two are equal if their difference
converges to 0. The point to notice here is that the only way
to make an infinite sequence of rationals is as a function from
the natural numbers to the Rationals. But this means that the only
values we can actually create are computable (and hence countable).
However this doesn't stop us proving things about Reals because
the type of functions from Nat to Real conceptualy extends beyond
ones that can be represented in a finite block of code.

For relevant wombat code, see Appendix C.

=== Equality
Primitive types have computable equality and inequality. This is
typically just whether their values as bitstrings are or are not the
same.

Other types have equality and inequality `Prop`s. For ordinary types
representing data these are usually computable. For types that involve
a computational element there will not be a general method, using the
types properties, that can confirm that 2 values are equal or not.
However there can be a definition of the `Prop` type that declares
what needs to be proved to establish equality or inequality.

Other types inherit some equality from their implmentations. Every type
`T` has a function from pairs of `T` values to a `Prop` type `Eq%(T)(x,y)`,
and another to `Neq%(T)(x,y)`. Suppose that `T` is the type of total functions
from `X` to `Y`. Then we declare `Eq%(X=>>Y)(f,g)` to specify that
equal values of X always go to equal values of Y, so
```
foreach X:Type,Y:Type, f:(X=>>Y),g:(X=>>Y) do 
    Eq%(X=>>Y) (f,g) =
        ∀%{X`x1*X`x2=>>Prop: Eq%(X)(x1,x2) Implies% Eq%(Y)(f x1, g x2) };
    Neq%(X=>>Y)(f,g) = 
        ∃%{X`x1*X`x2=>>Prop: Eq%(X)(x1,x2) And% Neq%(Y)(f x1, g x2) }; 
od;
```
The `=` in the above look like a declaration, but actually they are
just a constraint. The rule is that constraints turn into declarations
when not meeting contrary constraints. We have another constraint
when `f` and `g` have the same implementation, and those constraints
agree where both are defined.

