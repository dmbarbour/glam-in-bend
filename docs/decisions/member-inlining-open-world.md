# Member inlining stays valid for objects made at run time

`member-inlining-open-world` · maintainer · rev 5aefeae

**Context.** A call through an object's members costs about 77 K
instructions a step where the module's functions, inlined in the arena,
cost about 21 K (the Inlining plan's `inline-members.price`). A member's
template is shared by every instance that mixes its body in, so that its
binding of `self.f` is final only per instance. Syntax.md makes objects
expressions, anonymous or named, extending any expression, so that
instances may come into being as the program runs and override any
member; this build declares every object. Devirtualizing a body's calls
to the members nothing overrides would be cheapest, and valid only while
every instance is known when the program starts.

**Decision.** The maintainer (2026-12-21), asked whether member
inlining may assume every object is known at start or must stay valid
for objects created at run time: "Stay valid at run time."

**Consequences.**
- No member's call is compiled against a binding that an object made
  later could override: a body's templates stay free of its callees'
  bindings.
- Member inlining is staged where an instance's binding is final: a
  template made for the instance at its making, or its member cells'
  recipes evaluated early, each at the instance's creation, the book's
  or the run's.

**Rule lives in:** docs/plans/Inlining_2026-12-18.md, `inline-members`.
