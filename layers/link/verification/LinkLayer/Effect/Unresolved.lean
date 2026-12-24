import LinkLayer.Effect.Pending
import Library
import FictionetLayerLink

/-! # `Link::unresolved`, the one place proofs read it

`unresolved` is the link's decision for an Ethernet next hop with no link
address yet. A hop whose resolution failed and cools down is refused
(RFC 1122 2.3.2.1, RFC 4861 7.2.2). An IPv4 hop the link cannot ask for,
having no IPv4 address, is refused (RFC 826); an IPv6 hop with no address
assigned or under test to solicit from is refused (RFC 4861 7.2.2).
With the token counter exhausted, only existing IPv6 episodes can wait.

`unresolved` answers in the type of `Link::decide`'s answer (a header
carrying the destination link address and the IPv4 neighbour place), but
never a header now. `unresolved_effect` states a run as `UnresolvedRun`. It
is the only proof that unfolds `Link.unresolved`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- IPv6 can keep waiting when a token is available or it already has one. -/
def ResolutionRoom (s : Link M A N O N6 R6 D6 Ow OU) (address : Std.Array U8 16#usize) : Prop :=
  s.resolution_serial ≠ core.num.U64.MAX ∨
    ∃ token, Link.resolving6 mem s (core.num.U128.from_be_bytes address) = ok (some token)

/-- The effect relation of `unresolved`, for an answer of any header type
`H`: it never answers a header now. -/
inductive UnresolvedRun {H : Type} (s : Link M A N O N6 R6 D6 Ow OU)
    (hop : fictionet_core.addresses.Address) :
    fictionet_core.layer.Sending H fictionet_interface_datagrams.SendRefusal → Prop
  /-- Its resolution failed and cools down: refused. -/
  | failed (failed : Link.resolution_failed mem s hop = ok true) :
      UnresolvedRun s hop (.Never .LocalNetwork)
  /-- An IPv4 hop, and no IPv4 address to ask from: refused. -/
  | unaddressed {a : Std.Array U8 4#usize} (v4 : hop = .V4 a)
      (failed : Link.resolution_failed mem s hop = ok false)
      (unaddressed : s.addresses_len = 0#usize) :
      UnresolvedRun s hop (.Never .LocalNetwork)
  /-- An IPv4 hop the link can ask for: later. -/
  | waitingV4 {a : Std.Array U8 4#usize} (v4 : hop = .V4 a)
      (failed : Link.resolution_failed mem s hop = ok false)
      (addressed : s.addresses_len ≠ 0#usize) :
      UnresolvedRun s hop .Later
  /-- A new IPv6 resolution would use an exhausted token supply: refused. -/
  | exhausted {a : Std.Array U8 16#usize} (v6 : hop = .V6 a)
      (failed : Link.resolution_failed mem s hop = ok false)
      (exhausted : s.resolution_serial = core.num.U64.MAX)
      (absent : Link.resolving6 mem s (core.num.U128.from_be_bytes a) = ok none) :
      UnresolvedRun s hop (.Never .LocalNetwork)
  /-- An IPv6 hop, and no address to solicit from: refused. -/
  | noSource {a : Std.Array U8 16#usize} {source : U128} {tentative : Bool} (v6 : hop = .V6 a)
      (failed : Link.resolution_failed mem s hop = ok false)
      (room : ResolutionRoom mem s a)
      (assigned : nd.Nd.assigned_source mem s.nd = ok source)
      (tentatives : nd.Nd.has_tentative mem s.nd = ok tentative)
      (none : source = 0#u128 ∧ tentative = false) :
      UnresolvedRun s hop (.Never .LocalNetwork)
  /-- An IPv6 hop with an address to solicit from: later. -/
  | waitingV6 {a : Std.Array U8 16#usize} {source : U128} {tentative : Bool} (v6 : hop = .V6 a)
      (failed : Link.resolution_failed mem s hop = ok false)
      (room : ResolutionRoom mem s a)
      (assigned : nd.Nd.assigned_source mem s.nd = ok source)
      (tentatives : nd.Nd.has_tentative mem s.nd = ok tentative)
      (some : ¬ (source = 0#u128 ∧ tentative = false)) :
      UnresolvedRun s hop .Later

theorem unresolved_to_run {s : Link M A N O N6 R6 D6 Ow OU} {hop : fictionet_core.addresses.Address}
    {o : fictionet_core.layer.Sending (Std.Array U8 6#usize × Usize)
      fictionet_interface_datagrams.SendRefusal}
    (h : Link.unresolved mem s hop = ok o) : UnresolvedRun mem s hop o := by
  unfold Link.unresolved at h
  obtain ⟨fail, failed, h⟩ := Library.bind_ok_inv h
  cases fail with
  | true =>
    simp only [↓reduceIte] at h
    cases Result.ok_injective h
    exact .failed failed
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hop with
    | V4 a =>
      simp only at h
      by_cases unaddressed : s.addresses_len = 0#usize
      · rw [ite_eq_left unaddressed] at h
        cases Result.ok_injective h
        exact .unaddressed rfl failed unaddressed
      · rw [ite_eq_right unaddressed] at h
        cases Result.ok_injective h
        exact .waitingV4 rfl failed unaddressed
    | V6 a =>
      simp only at h
      have finish (room : ResolutionRoom mem s a)
          (decideSource : (do
            let source ← nd.Nd.assigned_source mem s.nd
            let tentative ← nd.Nd.has_tentative mem s.nd
            if (source = 0#u128) && (¬ tentative)
            then ok (.Never .LocalNetwork)
            else ok .Later) = ok o) : UnresolvedRun mem s (.V6 a) o := by
        obtain ⟨source, assigned, run⟩ := Library.bind_ok_inv decideSource
        obtain ⟨tentative, tentatives, run⟩ := Library.bind_ok_inv run
        by_cases none : source = 0#u128 ∧ tentative = false
        · obtain ⟨zero, notTentative⟩ := none
          subst notTentative
          simp [zero] at run
          subst run
          exact .noSource rfl failed room assigned tentatives ⟨zero, rfl⟩
        · have cond : ((source = 0#u128) && (¬ tentative)) = false := by
            cases tentative <;> simp_all
          rw [cond, ite_eq_right Bool.false_ne_true] at run
          cases Result.ok_injective run
          exact .waitingV6 rfl failed room assigned tentatives none
      by_cases exhausted : s.resolution_serial = core.num.U64.MAX
      · rw [ite_eq_left exhausted] at h
        simp only [lift, Std.bind_ok] at h
        obtain ⟨token, resolves, h⟩ := Library.bind_ok_inv h
        cases token with
        | none =>
          have exactRefusal : .Never .LocalNetwork = o := Result.ok_injective h
          subst o
          exact .exhausted rfl failed exhausted resolves
        | some token => exact finish (Or.inr ⟨token, resolves⟩) h
      · rw [ite_eq_right exhausted] at h
        exact finish (Or.inl exhausted) h

theorem unresolved_of_run {s : Link M A N O N6 R6 D6 Ow OU} {hop : fictionet_core.addresses.Address}
    {o : fictionet_core.layer.Sending (Std.Array U8 6#usize × Usize)
      fictionet_interface_datagrams.SendRefusal}
    (run : UnresolvedRun mem s hop o) : Link.unresolved mem s hop = ok o := by
  unfold Link.unresolved
  cases run with
  | failed failed => simp [failed]
  | unaddressed v4 failed unaddressed =>
    subst v4
    simp [failed, unaddressed]
  | waitingV4 v4 failed addressed =>
    subst v4
    simp [failed, addressed]
  | exhausted v6 failed exhausted absent =>
    subst v6
    simp [failed, exhausted, lift, Std.bind_ok, absent, core.option.Option.is_none]
  | noSource v6 failed room assigned tentatives none =>
    subst v6
    obtain ⟨zero, notTentative⟩ := none
    by_cases exhausted : s.resolution_serial = core.num.U64.MAX
    · obtain ⟨_, existing⟩ := room.resolve_left (fun available => available exhausted)
      simp [failed, exhausted, lift, Std.bind_ok, existing, core.option.Option.is_none,
        assigned, tentatives, zero, notTentative]
    · simp [failed, exhausted, assigned, tentatives, zero, notTentative]
  | @waitingV6 a source tentative v6 failed room assigned tentatives some =>
    subst v6
    have sourceOk (zero : source = 0#u128) : tentative = true := by
      cases h : tentative
      · exact False.elim (some ⟨zero, h⟩)
      · rfl
    by_cases exhausted : s.resolution_serial = core.num.U64.MAX
    · obtain ⟨_, existing⟩ := room.resolve_left (fun available => available exhausted)
      simp [failed, exhausted, lift, Std.bind_ok, existing, core.option.Option.is_none,
        assigned, tentatives]; exact sourceOk
    · simp [failed, exhausted, assigned, tentatives]; exact sourceOk

theorem unresolved_effect (s : Link M A N O N6 R6 D6 Ow OU) (hop : fictionet_core.addresses.Address)
    (o : fictionet_core.layer.Sending (Std.Array U8 6#usize × Usize)
      fictionet_interface_datagrams.SendRefusal) :
    Link.unresolved mem s hop = ok o ↔ UnresolvedRun mem s hop o :=
  ⟨unresolved_to_run mem, unresolved_of_run mem⟩

/-- `unresolved` never answers a header now. -/
theorem UnresolvedRun.not_now {s : Link M A N O N6 R6 D6 Ow OU} {hop : fictionet_core.addresses.Address}
    {H : Type} {o : fictionet_core.layer.Sending H fictionet_interface_datagrams.SendRefusal}
    (run : UnresolvedRun mem s hop o) (h : fictionet_core.layer.Header H) :
    o ≠ .Now h := by
  cases run <;> simp

end LinkEffect
