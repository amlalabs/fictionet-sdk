import IpRustView
import IpGood

/-! # The frame of a step

`Rel` (`IpRustView.lean`) has two kinds of field. Twenty-one read the Rust
state: they say what each queue, table and counter holds. The other ten are
facts about the spec machine alone (`IpSpec.Good`) and that the
configuration is valid.

`Rep bytes s m` is the first kind, with the statements `Rel` has. A step
proof concludes `Rep` for the state the Rust returns and the spec machine it
chose. It never proves a spec-side field by hand: `Rel.close_of` takes them
from the admitted step.

* `Rel.rep`, `Rel.good`: the two halves of a `Rel`.
* `Rel.of_rep`: the two halves, with a valid configuration, are a `Rel`.
* `Rel.close`: from `Rel` and `IpSpec.Kept` before a step, the admitted
  spec step and `Rep` after it, `Rel` after it. Every spec-side field comes
  from `IpSpec.Good.admitted`. This is the only way a new proof reaches `Rel`
  after a step.
* `LowerStep.of_choice`, `UpperStep.of_choice`: close an arm. An arm is the
  engine's choice `t`, that `t` is a `Transition`, that `t` fits whenever
  any transition does (lower inputs), and what the Rust did: it returned the
  state that reads as `t`, or it left the engine as it was.
* `Rel.close_of`, `LowerStep.of_choice_of`, `UpperStep.of_choice_of`: the
  same without `Kept`, for a caller that proves the two fields of `Good`
  whose preservation needs `Kept` (`Rest`: `routeFamily`, `zeroHeaders`)
  itself. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip

namespace IpRust

section Frame

variable {B : Type} (bytes : B → List U8)

/-- The Rust state reads as the spec machine: the fields of `Rel` that
mention the Rust state, with the same statements. -/
structure Rep {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine) : Prop where
  now : m.now = s.now.val
  ttl : m.ttl = s.ttl.val
  hopLimit : m.hopLimit = s.hop_limit.val
  errorCredit : m.errorCredit = s.error_credit.val
  errorSendCredit : m.errorSendCredit = s.error_send_credit.val
  sizes : Q.val ≤ endRow ∧ S.val ≤ endRow ∧ F.val ≤ endRow
  received : ∃ xs, QueueProofs.Holds s.received xs ∧ m.received = xs.map (output bytes) ∧
    (∀ o ∈ xs, OutputIn bytes o) ∧ ∀ o ∈ xs, HandleFresh bytes s o
  transmitted : ∃ xs, QueueProofs.Holds s.transmitted xs ∧
    m.transmitted = xs.map (frame bytes) ∧ ∀ f ∈ xs, FrameIn bytes f
  icmp : ∃ xs, DequeProofs.Holds s.icmp xs ∧ m.icmpTransmitted = xs.map (outgoing bytes) ∧
    ∀ o ∈ xs, OutgoingIn bytes o
  delivered : LinksOk s.delivered [s.delivered_chain] ∧
    ∃ xs, ChainHolds s.delivered s.delivered_chain xs ∧ m.delivered = xs.map (delivery bytes) ∧
      ∀ d ∈ xs, DeliveryIn bytes d
  slots : LinksOk s.slots [s.slot_chain] ∧
    ∃ xs, ChainHolds s.slots s.slot_chain xs ∧
      LinksOk s.fragments (xs.map (fun r => r.fragments)) ∧
      List.Forall₂ (fun r e => ∃ fs, ChainHolds s.fragments r.fragments fs ∧
        Arranged bytes r fs e ∧ ∀ f ∈ fs, FragmentIn bytes f) xs m.slots ∧
      ∀ r ∈ xs, ReassemblyIn bytes r
  recent : ∃ xs, DequeProofs.Holds s.recent xs ∧
    m.recent = xs.map (recentRow (conf s.config Q S F H).mdl) ∧
    xs.Pairwise (fun a b => a.at.val ≤ b.at.val) ∧ ∀ e ∈ xs, e.at.val ≤ s.now.val
  sent : ∃ xs, DequeProofs.Holds s.sent xs ∧
    m.sent = xs.map (sentRow bytes (2 * (conf s.config Q S F H).mdl)) ∧
    xs.Pairwise (fun a b => a.at.val ≤ b.at.val) ∧ (∀ p ∈ xs, SentIn bytes p) ∧
    ∀ p ∈ xs, p.at.val ≤ s.now.val
  paths : ∃ xs, RowsHolds s.paths xs ∧ m.pathMtu = xs.map path
  routes : ∃ xs, RowsHolds s.routes xs ∧ m.routes = xs.map route
  failed : ∃ xs, RowsHolds s.failed xs ∧ m.failed = xs.map (fun g => (isV6 g, addr g))
  controls : m.controls = []
  errors : m.errors = []
  storage : m.storage = s.storage.val
  issued : ∀ row ∈ rowsOf s.delivered s.delivered_chain, serialOf s row < s.next_serial.val
  ids : EntropyProofs.Inv EntropySpec.Generator.chacha20 () s.ids ∧
    (EntropyProofs.view s.ids).seed = EntropyProofs.seedOf s.config.id_seed

variable {bytes}

/-- A related state reads as its spec machine. -/
theorem Rel.rep {Q S F H : Usize} {s : engine.Ip B Q S F H} {m : IpSpec.Machine}
    (rel : Rel bytes s m) : Rep bytes s m :=
  { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit, errorCredit := rel.errorCredit
    errorSendCredit := rel.errorSendCredit, sizes := rel.sizes, received := rel.received
    transmitted := rel.transmitted, icmp := rel.icmp, delivered := rel.delivered
    slots := rel.slots, recent := rel.recent, sent := rel.sent, paths := rel.paths
    routes := rel.routes, failed := rel.failed, controls := rel.controls, errors := rel.errors
    storage := rel.storage, issued := rel.issued, ids := rel.ids }

/-- The spec machine of a related state is `Good`. -/
theorem Rel.good {Q S F H : Usize} {s : engine.Ip B Q S F H} {m : IpSpec.Machine}
    (rel : Rel bytes s m) : IpSpec.Good (conf s.config Q S F H) m :=
  { fits := rel.fits, distinct := rel.distinct, oneRoute := rel.oneRoute, onePath := rel.onePath
    pathFamily := rel.pathFamily, routeFamily := rel.routeFamily, oneFailed := rel.oneFailed
    freshSlots := rel.freshSlots, zeroHeaders := rel.zeroHeaders
    idle := ⟨rel.controls, rel.errors⟩ }

/-- A state that reads as a `Good` machine, under a valid configuration, is
related to it. -/
theorem Rel.of_rep {Q S F H : Usize} {s : engine.Ip B Q S F H} {m : IpSpec.Machine}
    (rep : Rep bytes s m) (good : IpSpec.Good (conf s.config Q S F H) m)
    (valid : (conf s.config Q S F H).Valid) : Rel bytes s m :=
  { now := rep.now, ttl := rep.ttl, hopLimit := rep.hopLimit, errorCredit := rep.errorCredit
    errorSendCredit := rep.errorSendCredit, sizes := rep.sizes, received := rep.received
    transmitted := rep.transmitted, icmp := rep.icmp, delivered := rep.delivered
    slots := rep.slots, recent := rep.recent, sent := rep.sent, paths := rep.paths
    routes := rep.routes, failed := rep.failed, controls := rep.controls, errors := rep.errors
    storage := rep.storage, fits := good.fits, distinct := good.distinct
    oneRoute := good.oneRoute, onePath := good.onePath, pathFamily := good.pathFamily
    routeFamily := good.routeFamily, oneFailed := good.oneFailed, freshSlots := good.freshSlots
    zeroHeaders := good.zeroHeaders, valid := valid, issued := rep.issued, ids := rep.ids }

end Frame

/-- The two fields of `IpSpec.Good` that `IpSpec.admitted_otherFields` does
not carry across an admitted step. -/
structure Rest (m : IpSpec.Machine) : Prop where
  routeFamily : ∀ r ∈ m.routes, r.gateway.length = if r.ipv6 then 16 else 4
  zeroHeaders : ∀ e ∈ m.slots, IpSpec.ZeroHasHeader e

section Close

variable {B : Type} {bytes : B → List U8}

theorem Rel.rest {Q S F H : Usize} {s : engine.Ip B Q S F H} {m : IpSpec.Machine}
    (rel : Rel bytes s m) : Rest m :=
  ⟨rel.routeFamily, rel.zeroHeaders⟩

/-- `Rel` after a step: from `Rel` before it, the admitted spec step, `Rep`
after it, and the two fields of `Rest`. -/
theorem Rel.close_of {Q S F H : Usize} {s s' : engine.Ip B Q S F H} {m m' : IpSpec.Machine}
    {msg : IpSpec.Message} (rel : Rel bytes s m) (cfg' : s'.config = s.config)
    (adm : IpSpec.Admitted (conf s.config Q S F H) m msg m') (rep : Rep bytes s' m')
    (rest : Rest m') : Rel bytes s' m' := by
  obtain ⟨fits, distinct, oneRoute, onePath, pathFamily, oneFailed, fresh, idle⟩ :=
    IpSpec.admitted_otherFields rel.valid rel.good adm
  refine Rel.of_rep rep ?_ (by rw [cfg']; exact rel.valid)
  rw [cfg']
  exact
    { fits := fits, distinct := distinct, oneRoute := oneRoute, onePath := onePath
      pathFamily := pathFamily, routeFamily := rest.routeFamily, oneFailed := oneFailed
      freshSlots := fresh, zeroHeaders := rest.zeroHeaders, idle := idle }

/-- A lower input, from the engine's choice `t`: `t` is a transition, `t`
fits whenever any transition fits, and the Rust either returned the state
that reads as `t` (when `t` fits) or left the engine as it was (when it does
not, which the spec admits as a congestion drop). -/
theorem LowerStep.of_choice_of {Q S F H : Usize} {s s' : engine.Ip B Q S F H}
    {m t : IpSpec.Machine} {msg : IpSpec.Message} (rel : Rel bytes s m) (lower : msg.lower)
    (step : IpSpec.Transition (conf s.config Q S F H) m msg t)
    (least : (∃ after, IpSpec.Transition (conf s.config Q S F H) m msg after ∧
        after.Fits (conf s.config Q S F H)) → t.Fits (conf s.config Q S F H))
    (cfg' : s'.config = s.config) (hs : HandlesStep s s')
    (rust : (t.Fits (conf s.config Q S F H) ∧ Rep bytes s' t ∧ Rest t) ∨
      (¬ t.Fits (conf s.config Q S F H) ∧ s' = s)) :
    LowerStep bytes s m msg s' := by
  refine ⟨cfg', hs, ?_⟩
  rcases rust with ⟨fits, rep, rest⟩ | ⟨full, same⟩
  · exact ⟨t, .accept step fits, rel.close_of cfg' (.accept step fits) rep rest⟩
  · subst same
    exact ⟨m, .congested lower ⟨t, step⟩ (fun h => full (least h)), rel⟩

/-- An upper input, from the engine's choice or its refusal: taken, the
Rust returned the state that reads as a fitting transition `t`; refused, it
left the engine as it was and no transition fits. -/
theorem UpperStep.of_choice_of {Q S F H : Usize} {s s' : engine.Ip B Q S F H}
    {m : IpSpec.Machine} {msg : IpSpec.Message} {r : Bool} (rel : Rel bytes s m)
    (upper : ¬ msg.lower) (cfg' : s'.config = s.config) (hs : HandlesStep s s')
    (rust : (r = true ∧ ∃ t, IpSpec.Transition (conf s.config Q S F H) m msg t ∧
        t.Fits (conf s.config Q S F H) ∧ Rep bytes s' t ∧ Rest t) ∨
      (r = false ∧ s' = s ∧ ∀ after, IpSpec.Transition (conf s.config Q S F H) m msg after →
        ¬ after.Fits (conf s.config Q S F H))) :
    UpperStep bytes s m msg r s' := by
  refine ⟨cfg', hs, ?_⟩
  rcases rust with ⟨taken, t, step, fits, rep, rest⟩ | ⟨refused, same, none⟩
  · subst taken
    simp only [↓reduceIte]
    exact ⟨t, .accept step fits, rel.close_of cfg' (.accept step fits) rep rest⟩
  · subst refused
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨same, ?_⟩
    rintro ⟨after, adm⟩
    have fits : after.Fits (conf s.config Q S F H) := adm.fits rel.fits
    exact none after (adm.upper upper) fits

theorem Rest.of_good {cfg : IpSpec.Config} {m : IpSpec.Machine} (good : IpSpec.Good cfg m) :
    Rest m :=
  ⟨good.routeFamily, good.zeroHeaders⟩

/-- `Rel` after a step: from `Rel` and `Kept` before it, the admitted spec
step, and `Rep` after it. -/
theorem Rel.close {Q S F H : Usize} {s s' : engine.Ip B Q S F H} {m m' : IpSpec.Machine}
    {msg : IpSpec.Message} (rel : Rel bytes s m) (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (cfg' : s'.config = s.config)
    (adm : IpSpec.Admitted (conf s.config Q S F H) m msg m') (rep : Rep bytes s' m') :
    Rel bytes s' m' :=
  rel.close_of cfg' adm rep (Rest.of_good (IpSpec.Good.admitted rel.valid rel.good kept adm))

/-- A lower input, from the engine's choice `t` (`LowerStep.of_choice_of`,
with the spec-side fields from `Kept`). -/
theorem LowerStep.of_choice {Q S F H : Usize} {s s' : engine.Ip B Q S F H}
    {m t : IpSpec.Machine} {msg : IpSpec.Message} (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m) (lower : msg.lower)
    (step : IpSpec.Transition (conf s.config Q S F H) m msg t)
    (least : (∃ after, IpSpec.Transition (conf s.config Q S F H) m msg after ∧
        after.Fits (conf s.config Q S F H)) → t.Fits (conf s.config Q S F H))
    (cfg' : s'.config = s.config) (hs : HandlesStep s s')
    (rust : (t.Fits (conf s.config Q S F H) ∧ Rep bytes s' t) ∨
      (¬ t.Fits (conf s.config Q S F H) ∧ s' = s)) :
    LowerStep bytes s m msg s' := by
  refine LowerStep.of_choice_of rel lower step least cfg' hs ?_
  rcases rust with ⟨fits, rep⟩ | refused
  · exact .inl ⟨fits, rep,
      Rest.of_good (IpSpec.Good.admitted rel.valid rel.good kept (.accept step fits))⟩
  · exact .inr refused

/-- An upper input, from the engine's choice or its refusal
(`UpperStep.of_choice_of`, with the spec-side fields from `Kept`). -/
theorem UpperStep.of_choice {Q S F H : Usize} {s s' : engine.Ip B Q S F H}
    {m : IpSpec.Machine} {msg : IpSpec.Message} {r : Bool} (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (upper : ¬ msg.lower) (cfg' : s'.config = s.config) (hs : HandlesStep s s')
    (rust : (r = true ∧ ∃ t, IpSpec.Transition (conf s.config Q S F H) m msg t ∧
        t.Fits (conf s.config Q S F H) ∧ Rep bytes s' t) ∨
      (r = false ∧ s' = s ∧ ∀ after, IpSpec.Transition (conf s.config Q S F H) m msg after →
        ¬ after.Fits (conf s.config Q S F H))) :
    UpperStep bytes s m msg r s' := by
  refine UpperStep.of_choice_of rel upper cfg' hs ?_
  rcases rust with ⟨taken, t, step, fits, rep⟩ | refused
  · exact .inl ⟨taken, t, step, fits, rep,
      Rest.of_good (IpSpec.Good.admitted rel.valid rel.good kept (.accept step fits))⟩
  · exact .inr refused

end Close

end IpRust

#print axioms IpRust.Rel.rep
#print axioms IpRust.Rel.good
#print axioms IpRust.Rel.of_rep
#print axioms IpRust.Rel.close_of
#print axioms IpRust.LowerStep.of_choice_of
#print axioms IpRust.UpperStep.of_choice_of
#print axioms IpRust.Rel.close
#print axioms IpRust.LowerStep.of_choice
#print axioms IpRust.UpperStep.of_choice
