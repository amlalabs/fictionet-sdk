import RfcFormIpHost

/-! # Parts of the RFC host state IP refines

`SpecPart` names each field of `FictionetSpec.Ip.Host.Whole.State`.
`SpecPart.Same p q q'` says `q'` keeps part `p` of `q`.

Invariant frames name the `SpecPart`s a step changes next to the native
`IpRecord.Part`s; every other part is carried from the old state. -/

open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpRecord

/-- One field of `Whole.State`. -/
inductive SpecPart where
  | paths | owed | errors6 | sent4 | sent6 | sent6Frag | reasm | slots | ring | held
  | acquiring4 | pmtu4 | linkMtu6
  deriving DecidableEq, Repr

/-- `q'` keeps part `p` of `q`. -/
def SpecPart.Same : SpecPart → Whole.State → Whole.State → Prop
  | .paths, q, q' => q'.paths = q.paths
  | .owed, q, q' => q'.owed = q.owed
  | .errors6, q, q' => q'.errors6 = q.errors6
  | .sent4, q, q' => q'.sent4 = q.sent4
  | .sent6, q, q' => q'.sent6 = q.sent6
  | .sent6Frag, q, q' => q'.sent6Frag = q.sent6Frag
  | .reasm, q, q' => q'.reasm = q.reasm
  | .slots, q, q' => q'.slots = q.slots
  | .ring, q, q' => q'.ring = q.ring
  | .held, q, q' => q'.held = q.held
  | .acquiring4, q, q' => q'.acquiring4 = q.acquiring4
  | .pmtu4, q, q' => q'.pmtu4 = q.pmtu4
  | .linkMtu6, q, q' => q'.linkMtu6 = q.linkMtu6

/-- Every part in `ps` is kept from `q` to `q'`. -/
def SpecAgree (ps : List SpecPart) (q q' : Whole.State) : Prop :=
  ∀ p ∈ ps, p.Same q q'

end IpRecord
