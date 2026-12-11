import StackProofs.Top.Driven.Rel
import Library

/-! # The driven steps' kit: one part within a call, then the stack

A driven step (`Step/Driven/`) follows the stack's fused code one layer
call at a time. Between calls each part is `Holds`: related by its relation
to a log `l` and to what crossed its sides `h`, the log `l` grown from the
call's starting log `g` by events at the clock `g` reads at the call's time
`T` (`Stamped`). Each helper here reads one clause of a layer's
`Machines.Calls.MeetsRfc` at `T` and grows `Holds` by it:

* `holds_pull`, `holds_want`, `holds_prepare` (with `EmitsAt`, what the
  prepared output's `emit` does, and its `unsent`), `holds_emit`,
  `holds_never`, `holds_wrap`, `holds_arrive_done`;
* `rel_holds`: a related state's four parts `Holds` at the start of a call,
  at any `T`;
* `within_of_holds`: four parts that `Holds`, joined, with the stack's own
  facts, are `StackWithin`: what `MeetsRfc.keeps` concludes. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

/-- A bind returns when its first step returns and the rest does from its
answer. -/
theorem bind_ex {α β : Type} {m : Result α} {f : α → Result β} {a : α} (hm : m = ok a)
    (hf : ∃ b, f a = ok b) : ∃ b, Aeneas.Std.bind m f = ok b := by
  rw [hm, Std.bind_ok]
  exact hf

/-! ## One part -/

section Layer

variable {S E B U W D Bl Ab Rq Ur Rd Rf Q A N K : Type}
  {m : fictionet_core.layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A} {r : Rfc E B U W D}
  {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
  {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
  {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
  {g : List E} {T : U64}

/-- A part at `s` within a call at `T` from the log `g`: related to the log
`l` and to what crossed `h`, `l` being `g` grown by events at the clock `g`
reads at `T`. -/
def Holds {H : Type} (Rel : S → List E → List H → Prop) (r : Rfc E B U W D) (g : List E) (T : U64)
    (s : S) (l : List E) (h : List H) : Prop :=
  Rel s l h ∧ Stamped r g T l

theorem Holds.start {H : Type} {Rel : S → List E → List H → Prop} {s : S} {h : List H}
    (rel : Rel s g h) : Holds Rel r g T s g h :=
  ⟨rel, Stamped.refl g T⟩

/-- Events at the call's clock grow a part that holds. -/
theorem Holds.grow {H : Type} {Rel : S → List E → List H → Prop} {s s' : S} {l es : List E}
    {h h' : List H} (o : Holds Rel r g T s l h) (rel : Rel s' (l ++ es) h')
    (at' : r.At (r.clock l T) es) (on : OnTime r l es (r.clock l T) (r.clock l T)) :
    Holds Rel r g T s' (l ++ es) h' :=
  ⟨rel, o.2.grow at' on⟩

/-- What `emit` of a prepared output `hd` does from `s`, related to `l` and
`h`: it writes `hd.len` octets, and events at the call's clock make them an
output down. -/
def EmitsAt (m : fictionet_core.layer.Takes S Bl Ab Rf Ur Rq Rd N K) (r : Rfc E B U W D)
    (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop) (s : S) (l : List E)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (hd : fictionet_core.layer.Header Rd) (now : U64) : Prop :=
  ∀ out : Slice U8, out.length = hd.len.val →
    ∃ s' out' es, m.LayerInst.emit s now out = ok (s', out') ∧ out'.length = hd.len.val ∧
      Rel s' (l ++ es) (h ++ [.down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)

variable {s : S} {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}

/-- `pull` at the call. -/
theorem holds_pull (hm : Machines.Calls.MeetsRfc m api r rd bound back backUp Rel sized sizedDown)
    (o : Holds Rel r g T s l h) :
    ∃ p s' es, m.pull s T = ok (p, s') ∧ Holds Rel r g T s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l T) es := by
  obtain ⟨p, s', es, e, rel', at', on, -⟩ := hm.pull T o.1
  exact ⟨p, s', es, e, o.grow rel' at' on, at'⟩

/-- `want` at the call. -/
theorem holds_want (hm : Machines.Calls.MeetsRfc m api r rd bound back backUp Rel sized sizedDown)
    (o : Holds Rel r g T s l h) (rq : Rq) :
    ∃ s' es, m.LayerInst.want s T rq = ok s' ∧ Holds Rel r g T s' (l ++ es) h := by
  obtain ⟨s', es, e, rel', at', on⟩ := hm.want T rq o.1
  exact ⟨s', es, e, o.grow rel' at' on⟩

/-- `prepare` at the call; a prepared output's `emit` and `unsent`. -/
theorem holds_prepare (hm : Machines.Calls.MeetsRfc m api r rd bound back backUp Rel sized sizedDown)
    (o : Holds Rel r g T s l h) :
    ∃ out s' es, m.LayerInst.prepare s T = ok (out, s') ∧ Holds Rel r g T s' (l ++ es) h ∧
      ∀ hd, out = some hd → hd.len.val ≤ bound ∧ sizedDown hd.requested hd.len.val ∧
        EmitsAt m r Rel s' (l ++ es) h hd T ∧
        ∀ f : N, ∃ s'' es', m.LayerInst.unsent s' T f = ok s'' ∧
          Holds Rel r g T s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) := by
  obtain ⟨out, s', es, e, rel', at', hsome, hnone⟩ := hm.prepare T o.1
  cases out with
  | none =>
    obtain ⟨on, -⟩ := hnone rfl
    exact ⟨none, s', es, e, ⟨rel', o.2.grow_quiet at' on⟩, fun hd hc => by cases hc⟩
  | some hd₀ =>
    obtain ⟨len, szd, on, emit, unsent, -⟩ := hsome hd₀ rfl
    have o' : Holds Rel r g T s' (l ++ es) h := o.grow rel' at' on
    refine ⟨some hd₀, s', es, e, o', fun hd hc => ?_⟩
    cases hc
    refine ⟨len, szd, fun out' hlen => ?_, fun f => ?_⟩
    · obtain ⟨s'', out'', es', e', len', rel'', at'', on''⟩ := emit out' hlen
      exact ⟨s'', out'', es', e', len', by simpa using rel'', at'', on''⟩
    · obtain ⟨s'', es', e', rel'', at'', on''⟩ := unsent f
      exact ⟨s'', es', e', o'.grow rel'' at'' on''⟩

/-- **A settled plan's `emit`.** From a related state at which `prepare`
answers `some hd` and leaves the state as it is, the `emit` of `hd` writes
it and keeps the relation, its events those of that `prepare` and of the
`emit`, at the call's clock and on time. -/
theorem emits_of_settled (hm : Machines.Calls.MeetsRfc m api r rd bound back backUp Rel sized sizedDown)
    {hd : fictionet_core.layer.Header Rd} (rel : Rel s l h)
    (fix : m.LayerInst.prepare s T = ok (some hd, s)) : EmitsAt m r Rel s l h hd T := by
  obtain ⟨o, s', es, e, -, at', hsome, -⟩ := hm.prepare T rel
  rw [fix] at e
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj e
  obtain ⟨-, -, on, emit, -⟩ := hsome hd rfl
  intro out hlen
  obtain ⟨s'', out', es', e', len', rel'', at'', on''⟩ := emit out hlen
  rw [clock_append_at at'] at at'' on''
  exact ⟨s'', out', es ++ es', e', len', by simpa [List.append_assoc] using rel'',
    at_append at' at'', fun x => by simpa using on'' (on x)⟩

/-- `emit` of a prepared output. -/
theorem holds_emit {hd : fictionet_core.layer.Header Rd} (o : Holds Rel r g T s l h)
    (em : EmitsAt m r Rel s l h hd T) (out : Slice U8) (hlen : out.length = hd.len.val) :
    ∃ s' out' es, m.LayerInst.emit s T out = ok (s', out') ∧ out'.length = hd.len.val ∧
      Holds Rel r g T s' (l ++ es) (h ++ [.down (.unit hd.requested out'.val)]) := by
  obtain ⟨s', out', es, e, len, rel', at', on⟩ := em out hlen
  exact ⟨s', out', es, e, len, o.grow rel' at' on⟩

/-- `header` answers. -/
theorem holds_header (hm : Machines.Calls.MeetsRfc m api r rd bound back backUp Rel sized sizedDown)
    (o : Holds Rel r g T s l h) (rq : Rq) : ∃ x, m.LayerInst.header s rq = ok x := by
  obtain ⟨x, e, -⟩ := hm.header rq o.1
  exact ⟨x, e⟩

/-- `header` answered `Never f`: events at the call take the SEND and hand
its error up, the state as it is. -/
theorem holds_never (hm : Machines.Calls.MeetsRfc m api r rd bound back backUp Rel sized sizedDown)
    (o : Holds Rel r g T s l h) {rq : Rq} {f : N}
    (e : m.LayerInst.header s rq = ok (.Never f)) :
    ∃ es, Holds Rel r g T s (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) := by
  obtain ⟨x, ex, -, -, hnever⟩ := hm.header rq o.1
  rw [e] at ex
  obtain rfl := Library.ok_inj ex
  obtain ⟨es, rel', at', on⟩ := hnever f rfl T
  exact ⟨es, o.grow rel' at' on⟩

/-- `header` answered `Now hd`: its lengths are bounded. -/
theorem holds_now_bound (hm : Machines.Calls.MeetsRfc m api r rd bound back backUp Rel sized sizedDown)
    (o : Holds Rel r g T s l h) {rq : Rq} {hd : fictionet_core.layer.Header Rd}
    (e : m.LayerInst.header s rq = ok (.Now hd)) : hd.len.val ≤ bound ∧ hd.least.val ≤ bound := by
  obtain ⟨x, ex, hnow, -⟩ := hm.header rq o.1
  rw [e] at ex
  obtain rfl := Library.ok_inj ex
  obtain ⟨b₁, b₂, -⟩ := hnow hd rfl
  exact ⟨b₁, b₂⟩

/-- `header` answered `Now hd`: `wrap` writes the header in front of the
unit and events at the call take the unit and hand the frame down. -/
theorem holds_wrap (hm : Machines.Calls.MeetsRfc m api r rd bound back backUp Rel sized sizedDown)
    (o : Holds Rel r g T s l h) {rq : Rq} {hd : fictionet_core.layer.Header Rd}
    (e : m.LayerInst.header s rq = ok (.Now hd)) (out : Slice U8) (hlen : hd.len.val ≤ out.length)
    (hsz : sized rq (out.length - hd.len.val)) :
    ∃ s' out' es, m.LayerInst.wrap s T rq out = ok (s', out') ∧ out'.length = out.length ∧
      out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      Holds Rel r g T s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
        .down (.unit hd.requested (pad hd.least.val out'.val))]) := by
  obtain ⟨x, ex, hnow, -⟩ := hm.header rq o.1
  rw [e] at ex
  obtain rfl := Library.ok_inj ex
  obtain ⟨-, -, wrap, -⟩ := hnow hd rfl
  obtain ⟨s', out', es, ew, len, drop, -, rel', at', on⟩ := wrap T out hlen hsz
  exact ⟨s', out', es, ew, len, drop, o.grow rel' at' on⟩

/-- `arrive` answered `Done`: events at the call took the record, or left it
offered. -/
theorem holds_arrive_done (hm : Machines.Calls.MeetsRfc m api r rd bound back backUp Rel sized sizedDown)
    (o : Holds Rel r g T s l h) {b : Bl} {s' : S} (e : m.arrive s T b = ok (.Done, s')) :
    ∃ es, Holds Rel r g T s' (l ++ es) (h ++ [.below b]) ∨
      Holds Rel r g T s' (l ++ es) (h ++ [.offered b]) := by
  obtain ⟨a, s₁, ea, -, branch⟩ := hm.arrive T b o.1
  rw [e] at ea
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ea
  rcases branch with ⟨es, rel', at', on, -, -⟩ | ⟨-, -, -, es, rel', at', on⟩
  · exact ⟨es, Or.inl (o.grow (by simpa [answer] using rel' (by simp)) at' on)⟩
  · exact ⟨es, Or.inr (o.grow rel' at' on)⟩

end Layer

/-! ## The four parts -/

section Stack

variable {R MB : Usize}

variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
variable {E₁ E₂ E₃ E₄ Q₁ A₁ Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type}
variable {B₁ U₁ W₁ D₁ B₂ U₂ W₂ D₂ B₃ U₃ W₃ D₃ B₄ U₄ W₄ D₄ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
  {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {Rel₁ : LinkState → List E₁ → List (LinkEv Q₁ A₁) → Prop}
  {Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop}
  {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
  {Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ → List (UdpEv Q₄ X₄) → Prop}

/-- A related state's four parts hold at the start of a call at any `T`. -/
theorem rel_holds {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)}
    {H : List (DrivenEv Q₃ X₃ Q₄ X₄)} (hrel : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H) (T : U64) :
    ∃ h₁ h₂ hp h₃ h₄,
      Holds Rel₁ r₁ (bottoms g) T s.stack.link (bottoms g) h₁ ∧
      Holds Rel₂ r₂ (middles g) T s.stack.ip (middles g) h₂ ∧
      Holds Rel₃ r₃ (firsts g) T s.up.tcp (firsts g) h₃ ∧
      Holds Rel₄ r₄ (seconds g) T s.up.udp (seconds g) h₄ ∧
      Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL h₁ h₂ hp h₃ h₄ H ∧
      Own s := by
  obtain ⟨h₁, h₂, hp, h₃, h₄, e₁, e₂, e₃, e₄, j, own⟩ := hrel
  exact ⟨h₁, h₂, hp, h₃, h₄, .start e₁, .start e₂, .start e₃, .start e₄, j, own⟩

/-- **Four parts that hold, joined, with the stack's own facts, are within
the call**: what `MeetsRfc.keeps` asks of a call. -/
theorem within_of_holds {s' : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)}
    {T : U64} {H' : List (DrivenEv Q₃ X₃ Q₄ X₄)} {l₁ : List E₁} {l₂ : List E₂} {l₃ : List E₃}
    {l₄ : List E₄} {h₁ h₂ hp h₃ h₄}
    (o₁ : Holds Rel₁ r₁ (bottoms g) T s'.stack.link l₁ h₁)
    (o₂ : Holds Rel₂ r₂ (middles g) T s'.stack.ip l₂ h₂)
    (o₃ : Holds Rel₃ r₃ (firsts g) T s'.up.tcp l₃ h₃)
    (o₄ : Holds Rel₄ r₄ (seconds g) T s'.up.udp l₄ h₄)
    (j : Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL h₁ h₂ hp h₃ h₄ H')
    (own : Own s') :
    StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g T s' H' := by
  refine ⟨gather l₁ l₂ l₃ l₄, ⟨h₁, h₂, hp, h₃, h₄, ?_, ?_, ?_, ?_, j, own⟩, ?_, ?_, ?_, ?_⟩
  · simpa using o₁.1
  · simpa using o₂.1
  · simpa using o₃.1
  · simpa using o₄.1
  · simpa using o₁.2
  · simpa using o₂.2
  · simpa using o₃.2
  · simpa using o₄.2

end Stack

end StackDriven
