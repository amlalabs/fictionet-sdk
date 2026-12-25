import Ipv6Walk.Passes
import Ipv6Walk.Step

/-! # The walk over the headers: `ipv6.walk_loop` and `ipv6.walk` meet the spec's walk -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6Walk

open Ipv6WalkInternal

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

variable {R : Type} {inst : ipv6.Recognizes R} {cfg : Ipv6Config} (hrep : Represents inst cfg)
-- `ipv6::decode` hands every upper-layer protocol to its caller, so the node it
-- is read against recognizes them all (`R::upper` is the sender's, `ipv6::encode`'s).
variable (hup : ∀ n, cfg.recognizesUpper n = true)

namespace Ipv6WalkInternal

include hrep hup in
/-- The walk's loop: each step after the first is `walkChain`'s next. -/
theorem loop_spec (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ∀ n (going : ipv6.Step) (nh nhPos : Nat) (first : Bool) (pos : Nat) (nx : U8) (a f : Usize) (fst : Bool),
      bd.end.val - pos ≤ n → 40 ≤ pos → pos ≤ bd.end.val →
      StepRel cfg p bd (WC cfg p bd nh nhPos first pos) (WL cfg p bd nh nhPos first pos) pos going →
      ipv6.walk_loop inst going p bd nx a f fst ⦃ r => match r.2 with
        | .Next _ _ _ => False
        | .End t => (WC cfg p bd nh nhPos first pos).result = .ok (tailSpec t) ∧
            WL cfg p bd nh nhPos first pos = none
        | .Refused (.OptionLimit q) => WL cfg p bd nh nhPos first pos = some q.val
        | .Refused e =>
            (match spec6 e with | some err => Refuses (WC cfg p bd nh nhPos first pos) err | none => False) ∧
            WL cfg p bd nh nhPos first pos = none ⦄ := by
  intro n
  induction n with
  | zero =>
    intro going nh nhPos first pos nx a f fst hn h40 hle hrel
    cases going with
    | Next n' a' f' =>
      simp only [StepRel] at hrel; omega
    | End t =>
      rw [ipv6.walk_loop]; simpa [StepRel] using hrel
    | Refused e =>
      rw [ipv6.walk_loop]; cases e <;> simpa [StepRel, spec6] using hrel
  | succ n ih =>
    intro going nh nhPos first pos nx a f fst hn h40 hle hrel
    cases going with
    | Next n' a' f' =>
      simp only [StepRel] at hrel
      obtain ⟨hlt, hle', hres, hsoft, hwl⟩ := hrel
      rw [ipv6.walk_loop]
      apply WP.spec_bind (step_spec hrep hup p bd n' a' f' false hE (by omega) hle' hend)
      intro g hg
      have := ih g n'.val f'.val false a'.val n' a' f' false (by omega) (by omega) hle' hg
      apply WP.spec_mono this
      intro r hr
      split
      · rename_i heq; rw [heq] at hr; exact hr
      · rename_i t heq; rw [heq] at hr; simp only at hr; rw [← hres, ← hwl]; exact hr
      · rename_i q heq; rw [heq] at hr; simp only at hr; rw [← hwl]; exact hr
      · rename_i e hne heq
        rw [heq] at hr; simp only at hr
        cases e with
        | OptionLimit _ => exact absurd rfl (hne _)
        | Truncated | BadVersion | ExtOverrun _ | FragmentCut _ | OptionOverrun _
        | OptionUnrecognized _ _ | HopByHopMisplaced _ | RoutingUnrecognized _
        | FragmentMisaligned | FragmentTooLong _ | FirstFragmentIncomplete
        | IpsecMalformed _ _ | JumboMalformed _ =>
          simp only [spec6] at hr ⊢
          obtain ⟨⟨hr1, hn⟩, hlim⟩ := hr
          refine ⟨⟨?_, hn⟩, by rw [← hwl, hlim]⟩
          rcases hr1 with h | ⟨es, h1, h2'⟩
          · exact Or.inl (hsoft _ h)
          · exact Or.inr ⟨es, by rw [← hres, h1], h2'⟩
    | End t =>
      rw [ipv6.walk_loop]; simpa [StepRel] using hrel
    | Refused e =>
      rw [ipv6.walk_loop]; cases e <;> simpa [StepRel, spec6] using hrel

include hrep hup in
/-- The walk over the headers after the fixed header is `walkChain` and
`walkChainOptionLimit` from the IPv6 header's Next Header. -/
theorem walk_spec (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ipv6.walk inst p bd ⦃ r => match r with
      | .Ok (t, _) => (WC cfg p bd (byteAt (wire p.val) 6) 6 true 40).result = .ok (tailSpec t) ∧
          WL cfg p bd (byteAt (wire p.val) 6) 6 true 40 = none
      | .Err (.OptionLimit q) => WL cfg p bd (byteAt (wire p.val) 6) 6 true 40 = some q.val
      | .Err e =>
          (match spec6 e with | some err => Refuses (WC cfg p bd (byteAt (wire p.val) 6) 6 true 40) err | none => False) ∧
          WL cfg p bd (byteAt (wire p.val) 6) 6 true 40 = none ⦄ := by
  unfold ipv6.walk
  step with idx_spec p 6#usize (by simp only [show (6#usize : Usize).val = 6 from rfl]; omega) as ⟨nx, hnx⟩
  rw [ProtoIp.ipv6_HEADER_eq]
  apply WP.spec_bind (step_spec hrep hup p bd nx 40#usize 6#usize true hE (by simp) (by simpa using h40) hend)
  intro g hg
  have := loop_spec hrep hup p bd hE hend (bd.end.val - 40) g nx.val 6 true 40 nx 40#usize 6#usize true
    (by omega) (le_refl _) h40 (by simpa using hg)
  apply WP.spec_bind this
  intro r hr
  obtain ⟨fld, g1⟩ := r
  simp only at hr
  rw [hnx] at hr
  cases g1 with
  | Next _ _ _ => exact hr.elim
  | End t => simpa using hr
  | Refused e => cases e <;> simpa [spec6] using hr

end Ipv6WalkInternal

/-- What an accepted walk shows: it passes headers from the fixed header's Next Header to a last one, and
`StepShows` says what ended the walk there. -/
def WalkShows (cfg : Ipv6Config) (p : Slice U8) (bd : ipv6.Bounds) (tail : ipv6.Tail) (named : Usize) : Prop :=
  ∃ (nx m : U8) (b : Usize) (last : Bool), nx.val = byteAt (wire p.val) 6 ∧
    Passes cfg p bd nx 40#usize 6#usize true m b named last ∧ StepShows cfg p bd m b named last (.End tail)

/-- What a walk refused for a malformed AH or ESP shows: it passes headers from the fixed header's Next Header to
that one, named by the field at `named`. -/
def MalformedShows (cfg : Ipv6Config) (p : Slice U8) (bd : ipv6.Bounds) (named : Usize) : Prop :=
  ∃ (nx m : U8) (b : Usize) (last : Bool), nx.val = byteAt (wire p.val) 6 ∧
    Passes cfg p bd nx 40#usize 6#usize true m b named last ∧ (m.val = nhAuth ∨ m.val = 50)

include hrep in
private theorem loop_shows (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length) (named : Usize) (answer : ipv6.Step) :
    ∀ n (going : ipv6.Step) (nx : U8) (a field : Usize) (first : Bool),
      bd.end.val - a.val ≤ n → StepShows cfg p bd nx a field first going →
      ipv6.walk_loop inst going p bd nx a field first = ok (named, answer) →
      ∃ (m : U8) (b : Usize) (last : Bool),
        Passes cfg p bd nx a field first m b named last ∧ StepShows cfg p bd m b named last answer := by
  intro n
  induction n with
  | zero =>
    intro going nx a field first close shown run
    rw [ipv6.walk_loop.eq_def] at run
    match going with
    | .Refused _ | .End _ =>
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      exact ⟨nx, a, first, .here, shown⟩
    | .Next n' a' f' =>
      obtain ⟨-, ⟨-, ext⟩ | ⟨-, atom⟩⟩ := shown
      · have := ext.next_at; have := ext.inside; omega
      · have := atom.header_fits; omega
  | succ n ih =>
    intro going nx a field first close shown run
    rw [ipv6.walk_loop.eq_def] at run
    match going with
    | .Refused _ | .End _ =>
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      exact ⟨nx, a, first, .here, shown⟩
    | .Next n' a' f' =>
      obtain ⟨rfl, passed⟩ := shown
      have on : f'.val < a'.val ∧ a'.val ≤ bd.end.val := by
        rcases passed with ⟨-, ext⟩ | ⟨-, atom⟩
        · have := ext.next_at; have := ext.inside; omega
        · have := atom.next_at; have := atom.header_fits; omega
      cases next : ipv6.step inst p bd n' a' f' false with
      | ret g =>
        simp only [next, bind_ok] at run
        obtain ⟨m, b, last, way, ends⟩ := ih g n' a' f' false (by omega) (step_shows hrep p bd n' a' f' false hE on.2 next) run
        refine ⟨m, b, last, ?_, ends⟩
        rcases passed with ⟨kind, ext⟩ | ⟨kind, atom⟩
        · exact .extension kind ext way
        · exact .atomic kind atom way
      | vis _ _ => simp [next] at run
      | div => simp [next] at run

include hrep in
private theorem walk_ends (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ bd.end.val)
    {r : core.result.Result (ipv6.Tail × Usize) ipv6.Error} (run : ipv6.walk inst p bd = ok r) :
    ∃ (nx m : U8) (b named : Usize) (last : Bool) (answer : ipv6.Step), nx.val = byteAt (wire p.val) 6 ∧
      Passes cfg p bd nx 40#usize 6#usize true m b named last ∧ StepShows cfg p bd m b named last answer ∧
      r = (match answer with
        | .Next _ _ _ => .Err .Truncated
        | .End tail => .Ok (tail, named)
        | .Refused e => .Err e) := by
  unfold ipv6.walk at run
  obtain ⟨nx, read, named_at⟩ := ok_of_spec (idx_spec p 6#usize (by simp only [show (6#usize : Usize).val = 6 from rfl]; omega))
  rw [read, bind_ok, ProtoIp.ipv6_HEADER_eq] at run
  cases next : ipv6.step inst p bd nx 40#usize 6#usize true with
  | ret g =>
    simp only [next, bind_ok] at run
    cases looped : ipv6.walk_loop inst g p bd nx 40#usize 6#usize true with
    | ret answered =>
      obtain ⟨named, answer⟩ := answered
      rw [looped, bind_ok] at run
      obtain ⟨m, b, last, way, ends⟩ := loop_shows hrep p bd hE named answer bd.end.val g nx 40#usize 6#usize true
        (Nat.sub_le _ _) (step_shows hrep p bd nx 40#usize 6#usize true hE (by simpa using h40) next) looped
      refine ⟨nx, m, b, named, last, answer, named_at, way, ends, ?_⟩
      cases answer <;> exact (Result.ok_injective run).symm
    | vis _ _ => simp [looped] at run
    | div => simp [looped] at run
  | vis _ _ => simp [next] at run
  | div => simp [next] at run

include hrep in
/-- Whatever tail `ipv6::walk` accepts, `WalkShows` says how it came there. -/
theorem walk_shows (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ bd.end.val)
    {tail : ipv6.Tail} {named : Usize} (run : ipv6.walk inst p bd = ok (.Ok (tail, named))) :
    WalkShows cfg p bd tail named := by
  obtain ⟨nx, m, b, _, last, answer, first, way, ends, same⟩ := walk_ends (cfg := cfg) hrep p bd hE h40 run
  cases answer <;> cases same
  exact ⟨nx, m, b, last, first, way, ends⟩

include hrep in
/-- Whatever AH or ESP `ipv6::walk` refuses as malformed, `MalformedShows` says how it came there. -/
theorem walk_malformed_shows (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ bd.end.val)
    {at_ named : Usize} (run : ipv6.walk inst p bd = ok (.Err (.IpsecMalformed at_ named))) :
    MalformedShows cfg p bd named := by
  obtain ⟨nx, m, b, _, last, answer, first, way, ends, same⟩ := walk_ends (cfg := cfg) hrep p bd hE h40 run
  cases answer <;> cases same
  obtain ⟨rfl, ipsec⟩ := ends
  exact ⟨nx, m, b, last, first, way, ipsec⟩

end Ipv6Walk
