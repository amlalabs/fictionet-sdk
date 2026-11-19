import IpRustKeep6Released
import IpRustEcho6

/-! # `packet6`'s step theorem: the walk and its loop

`receive6::Ip::packet6` on an IPv6 packet (RFC 8200 3, 4 and 4.5): the base
checks (`Transition.malformed6`, `Transition.misaddressed6`), then the header
walk, one `step6` per header, in `receive6`'s loop.

* `walkMeasure`: what each turn of the loop lowers. A turn that goes on in
  the same packet moves past a Fragment header, so its position grows; a
  turn that goes on in a reassembled packet releases one more row.
* `receive6_loop_of`: the loop ends with what every ending turn gives, when
  every turn from a point where `Inv` holds ends or goes on, with the engine
  unchanged, to a point where `Inv` holds with a smaller measure.
* `Step6Goes`: one turn, in that form, from the walk invariant (`Walk6` and
  `Released6`) to `LowerStep` of the whole packet.
* `packet6_of_steps`: `packet6` takes every packet and is a spec step, given
  `Step6Goes` at every point of the walk.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

open FictionetSpec.Ip (byteAt)

section Packet6

variable {B : Type} (bytes : B → List U8)

/-! ## The loop -/

/-- What a turn of the walk lowers: the rows left to release first, then
how far the walk stands from the end of a `usize`. -/
def walkMeasure {S : Usize} (at_ : receive6.Walking) (released : receive6.Released S) : Nat :=
  (S.val - released.count.val) * 2 ^ 65 + (2 ^ 64 - at_.position.val)

/-- A turn that stays in the packet and moves past a header lowers the
measure. -/
theorem walkMeasure_later {S : Usize} {at_ at' : receive6.Walking}
    {released : receive6.Released S} (moved : at_.position.val < at'.position.val) :
    walkMeasure at' released < walkMeasure at_ released := by
  have := at'.position.hBounds
  unfold walkMeasure
  have : at'.position.val < 2 ^ 64 := by
    have h := at'.position.hBounds
    simp only [UScalarTy.numBits] at h
    rcases System.Platform.numBits_eq with e | e <;> rw [e] at h <;> omega
  omega

/-- A turn that releases one more row lowers the measure, wherever it
stands in the next packet. -/
theorem walkMeasure_release {S : Usize} {at_ at' : receive6.Walking}
    {released released' : receive6.Released S}
    (more : released'.count.val = released.count.val + 1) (room : released'.count.val ≤ S.val) :
    walkMeasure at' released' < walkMeasure at_ released := by
  have : at_.position.val < 2 ^ 64 := by
    have h := at_.position.hBounds
    simp only [UScalarTy.numBits] at h
    rcases System.Platform.numBits_eq with e | e <;> rw [e] at h <;> omega
  unfold walkMeasure
  have step : S.val - released.count.val = (S.val - released'.count.val) + 1 := by omega
  rw [step, Nat.add_mul, Nat.one_mul]
  omega

/-- One turn of the walk from a point where `Inv` holds: `step6` ends the
walk with an engine `Ends` holds of, or goes on with the engine unchanged
to a point where `Inv` holds, lowering the measure. -/
def StepGoes {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (Inv : B → receive6.Walking → receive6.Released S → Prop)
    (Ends : engine.Ip B Q S F H → Prop) (packet : B) (at_ : receive6.Walking)
    (released : receive6.Released S) : Prop :=
  (∃ s', receive6.Ip.step6 inst s packet at_ released = ok (.Done, s') ∧ Ends s') ∨
    ∃ packet' at' released', receive6.Ip.step6 inst s packet at_ released =
        ok (.Again packet' at' released', s) ∧
      Inv packet' at' released' ∧ walkMeasure at' released' < walkMeasure at_ released

/-- `receive6`'s loop ends with what an ending turn gives, when every turn
from a point where `Inv` holds is a `StepGoes`. -/
theorem receive6_loop_of {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (Inv : B → receive6.Walking → receive6.Released S → Prop)
    (Ends : engine.Ip B Q S F H → Prop)
    (step : ∀ packet at_ released, Inv packet at_ released →
      StepGoes inst s Inv Ends packet at_ released) :
    ∀ packet at_ released, Inv packet at_ released →
      ∃ s', receive6.Ip.receive6_loop inst released s packet at_ = ok s' ∧ Ends s' := by
  intro packet at_ released inv
  induction h : walkMeasure at_ released using Nat.strong_induction_on
    generalizing packet at_ released with
  | _ n ih =>
    rw [receive6.Ip.receive6_loop]
    rcases step packet at_ released inv with ⟨s', run, ends⟩ | ⟨packet', at', released', run, inv', lt⟩
    · exact ⟨s', by simp [run], ends⟩
    · obtain ⟨s', loop, ends⟩ := ih _ (h ▸ lt) packet' at' released' inv' rfl
      exact ⟨s', by simp [run, loop], ends⟩

/-! ## The walk's turns -/

/-- Where the walk of `.packet6 p0 lm` from `m` stands: the packet and the
point of its walk (`Walk6`), with the released rows freed in order giving
the spec state the walk stands in (`Released6`). Each completed reassembly
held a fragment, so that state holds at least one fragment row fewer than
`m` for each. -/
def WalkInv {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (p0 : List UInt8)
    (lm : Bool) (packet : B) (at_ : receive6.Walking) (released : receive6.Released S) : Prop :=
  ∃ m1, Walk6 (conf s.config Q S F H) m p0 lm m1 (octets (bytes packet)) at_ ∧
    Released6 s m released m1 ∧
    (m1.slots.map (fun e => e.2.fragments.length)).sum + released.count.val ≤
      (m.slots.map (fun e => e.2.fragments.length)).sum

/-- Every turn of the walk of `.packet6 p0 lm` from `s`, related to `m`,
ends it as a spec step of the whole packet or goes on to another point of
the same walk. -/
def Step6Goes {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) : Prop :=
  ∀ (p0 : List UInt8) (lm : Bool) (packet : B) (at_ : receive6.Walking)
    (released : receive6.Released S), WalkInv bytes s m p0 lm packet at_ released →
    StepGoes inst s (WalkInv bytes s m p0 lm) (fun s' => LowerStep bytes s m (.packet6 p0 lm) s')
      packet at_ released

/-! ## The base checks and the start of the walk -/

/-- The point where `packet6` starts the walk: the whole packet, the Next
Header of the IPv6 header, straight after it. -/
def startAt (limit : Usize) (nh : U8) (group : Bool) : receive6.Walking :=
  { limit, nh, position := 40#usize, field := 6#usize, order := walk6.Order.First, group,
    fragmented := false }

/-- The walk starts at the IPv6 header's Next Header of a well-formed,
addressed packet, from `m` itself, with nothing released. -/
theorem walk6_start {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (packet : B) (group : Bool) (limit : Usize) (nh : U8)
    (wf : IpSpec.WellFormed6 (octets (bytes packet)))
    (addressed : IpSpec.Addressed6 (conf s.config Q S F H) (octets (bytes packet)))
    (limitv : limit.val = 40 + IpSpec.payloadLength6 (octets (bytes packet)))
    (nhv : nh.val = byteAt (octets (bytes packet)) 6) :
    WalkInv bytes s m (octets (bytes packet)) group packet (startAt limit nh group)
      (receive6.Released.NONE S) := by
  refine ⟨m, ⟨wf, addressed, ?_, limitv, by simp [startAt], by simp [startAt],
    ?_, ?_, ?_⟩, Released6.start s m, by simp [receive6.Released.NONE]⟩
  · simp only [startAt]; have := wf.2.2; omega
  · simp only [startAt]; have : (40#usize).val = 40 := rfl; omega
  · intro mid h
    unfold ReceiveAt at h
    unfold TopReceive
    simp only [startAt, firstOf] at h
    rw [limitv, nhv] at h
    exact h
  · intro mid h
    unfold ReceiveAt
    unfold TopReceive at h
    simp only [startAt, firstOf]
    rw [limitv, nhv]
    exact h

/-- RFC 8200 3 and 4: `packet6` takes every IPv6 packet and is a spec step:
a packet that fails the base checks is dropped as it is
(`Transition.malformed6`, `Transition.misaddressed6`), any other is walked
from its first header, given that every turn of the walk ends it as a spec
step or goes on. -/
theorem packet6_of_steps {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (steps : Step6Goes bytes inst s m) (b : B) (group : Bool) :
    ∃ s', receive6.Ip.packet6 inst s b group = ok (true, s') ∧
      LowerStep bytes s m (.packet6 (octets (bytes b)) group) s' := by
  have same : LowerStep bytes s m (.packet6 (octets (bytes b)) group) s →
      ∃ s', ok (true, s) = ok (true, s') ∧
        LowerStep bytes s m (.packet6 (octets (bytes b)) group) s' :=
    fun h => ⟨s, rfl, h⟩
  have malformed : ¬ IpSpec.WellFormed6 (octets (bytes b)) →
      LowerStep bytes s m (.packet6 (octets (bytes b)) group) s := fun bad =>
    ⟨rfl, HandlesStep.refl s, m, .accept (.malformed6 m _ group bad) rel.fits, rel⟩
  obtain ⟨sl, hsl, slv⟩ := laws.read b
  have slen : sl.val.length = (octets (bytes b)).length := by rw [octets_length, slv]
  have oct : octets sl.val = octets (bytes b) := by rw [slv]
  unfold receive6.Ip.packet6
  simp only [hsl, bind_ok]
  by_cases short : Slice.len sl < 40#usize
  · have len : sl.val.length < 40 := short
    simp only [short, ↓reduceIte]
    exact same (malformed fun wf => by have := wf.1; omega)
  · have long : 40 ≤ sl.val.length := by
      have : ¬ sl.val.length < 40 := short
      omega
    obtain ⟨first, hfirst, fv⟩ := ok_of_spec
      (Slice.index_usize_spec sl 0#usize (by change 0 < sl.val.length; omega))
    change first = sl.val[0] at fv
    obtain ⟨version, hver, vv⟩ := ok_of_spec
      (U8.ShiftRight_IScalar_spec (x := first) (y := 4#i32) (by decide) (by decide))
    have b0 : byteAt (octets (bytes b)) 0 = first.val := by
      rw [← oct, ← val_of_octets sl.val 0 (by omega), ← fv]
    have ver : version.val = first.val / 16 := by
      rw [vv.1, Nat.shiftRight_eq_div_pow]
      rfl
    simp only [short, ↓reduceIte, hfirst, hver, bind_ok]
    by_cases wrong : version != 6#u8
    · have no : first.val / 16 ≠ 6 := by
        have : version.val ≠ 6 := by simpa [u_eq] using wrong
        omega
      simp only [wrong, ↓reduceIte]
      exact same (malformed fun wf => no (b0 ▸ wf.2.1))
    · have six : first.val / 16 = 6 := by
        have : version.val = 6 := by simpa [u_eq] using wrong
        omega
      obtain ⟨n, hn, nv⟩ := payload_length6_spec sl
      rw [oct] at nv
      obtain ⟨rest, hrest, restv⟩ := ok_of_spec
        (Usize.sub_spec (x := Slice.len sl) (y := 40#usize) (by exact long))
      have restv' : rest.val = sl.val.length - 40 := by simpa using restv.1
      simp only [wrong, hn, bind_ok, hrest, Bool.false_eq_true, ↓reduceIte]
      by_cases over : n > rest
      · have big : rest.val < n.val := over
        simp only [over, ↓reduceIte]
        exact same (malformed fun wf => by have := wf.2.2; omega)
      · have fit : n.val ≤ rest.val := by
          have : ¬ rest.val < n.val := over
          omega
        have wf : IpSpec.WellFormed6 (octets (bytes b)) :=
          ⟨by omega, by rw [b0]; exact six, by omega⟩
        obtain ⟨limit, hlimit, limitv⟩ := ok_of_spec
          (Usize.add_spec (x := 40#usize) (y := n) (by scalar_tac))
        have limitv' : limit.val = 40 + IpSpec.payloadLength6 (octets (bytes b)) := by
          simp at limitv; omega
        obtain ⟨src, hsrc, sv⟩ := be128_spec sl 8#usize (by simp) (by simp; omega)
        obtain ⟨dst, hdst, dv⟩ := be128_spec sl 24#usize (by simp) (by simp; omega)
        have es : IpSpec.source6 (octets (bytes b)) = a16 src := by
          rw [sv, oct]; rfl
        have ed : IpSpec.destination6 (octets (bytes b)) = a16 dst := by
          rw [dv, oct]; rfl
        obtain ⟨a, ha, av⟩ := addressed6_spec inst s _ src dst es ed
        simp only [over, ↓reduceIte, hlimit, hsrc, hdst, ha, bind_ok]
        cases a with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact same ⟨rfl, HandlesStep.refl s, m,
            .accept (.misaddressed6 m _ group wf fun h => by simpa using av.mpr h) rel.fits, rel⟩
        | true =>
          have addressed := av.mp rfl
          obtain ⟨nh, hnh, nhv⟩ := ok_of_spec
            (Slice.index_usize_spec sl 6#usize (by change 6 < sl.val.length; omega))
          change nh = sl.val[6] at nhv
          have nhv' : nh.val = byteAt (octets (bytes b)) 6 := by
            rw [← oct, ← val_of_octets sl.val 6 (by omega), ← nhv]
          simp only [↓reduceIte, hnh, bind_ok]
          have start := walk6_start bytes s m b group limit nh wf addressed limitv' nhv'
          obtain ⟨s', loop, low⟩ := receive6_loop_of inst s (WalkInv bytes s m (octets (bytes b)) group)
            (fun s' => LowerStep bytes s m (.packet6 (octets (bytes b)) group) s')
            (steps (octets (bytes b)) group) b (startAt limit nh group)
            (receive6.Released.NONE S) start
          refine ⟨s', ?_, low⟩
          unfold receive6.Ip.receive6
          simp only [startAt] at loop
          simp [loop]

/-! ## The Fragment header's rows

`fragment6` at a Fragment header ends the walk (`Fragment6Done`) or goes on
(an atomic fragment in the same packet, a completed reassembly in the
rebuilt one). Every row of `Receive6` at a Fragment header is decided by
the fragment and the held reassembly of its key; `fragment6_goes` reads
them in the engine's order and takes each row's theorem. -/

/-- `fragment6` ends the walk as a spec step of the whole packet, or goes on
with the engine unchanged to another point of the walk, lowering the
measure. -/
def Fragment6Goes {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (p0 : List UInt8) (lm : Bool) (packet : B)
    (at_ : receive6.Walking) (fp field : Usize) (released : receive6.Released S) : Prop :=
  Fragment6Done bytes inst s m p0 lm packet at_ fp field released ∨
    ∃ packet' at' released', reassembly6.Ip.fragment6 inst s packet at_ fp field released =
        ok (.Again packet' at' released', s) ∧
      WalkInv bytes s m p0 lm packet' at' released' ∧
      walkMeasure at' released' < walkMeasure at_ released

/-- The row of `fragment6` not proved here, in the form its theorem will
take. `finish`: a fragment that completes its reassembly within 65,535
octets of payload and EMTU_R; the walk goes on in the rebuilt packet with
one more row released. -/
structure Fragment6Open {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) : Prop where
  finish : ∀ {m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S},
    Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released →
    (m1.slots.map (fun e => e.2.fragments.length)).sum + released.count.val ≤
      (m.slots.map (fun e => e.2.fragments.length)).sum →
    IpSpec.Queueable (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val fp.val →
    IpSpec.Fits6 (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val fp.val →
    IpSpec.Available (conf s.config Q S F H) m1 (IpSpec.key6 (octets (bytes packet)) fp.val) →
    (∀ r, m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) = some r →
      r.abandoned = false ∧
      (∀ old ∈ r.fragments,
        ¬ IpSpec.Overlap old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val) ∧
        ¬ IpSpec.SameFragment old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)) ∧
      IpSpec.EndFits r.fragments r.last
        (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)) →
    (∃ code, IpSpec.ReassemblyEcn (accumulated6 (conf s.config Q S F H) m1
      (octets (bytes packet)) at_.limit.val fp.val field.val at_.group).fragments code) →
    ∀ (n : Nat) (z : IpSpec.Zero), IpSpec.Finished (accumulated6 (conf s.config Q S F H) m1
      (octets (bytes packet)) at_.limit.val fp.val field.val at_.group) n z →
    z.header.length - 40 + n ≤ 65535 → z.header.length + n ≤ (conf s.config Q S F H).emtu6 →
    ∃ packet' at' released', reassembly6.Ip.fragment6 inst s packet at_ fp field released =
        ok (.Again packet' at' released', s) ∧
      WalkInv bytes s m p0 lm packet' at' released' ∧
      walkMeasure at' released' < walkMeasure at_ released

/-- The turns not proved here with two or more completed reassemblies on the
way, where `lend` sets the outer ones' storage aside and `settle` frees them
(the action's own theorems take fewer than two): an upper-layer header, a
Parameter Problem of the walk, and the three Parameter Problem rows of a
Fragment header. -/
structure Nested6Open {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) : Prop where
  upper : ∀ (m1 : IpSpec.Machine) (p0 : List UInt8) (lm : Bool) (packet : B)
    (at_ : receive6.Walking) (released : receive6.Released S),
    Walk6 (conf s.config Q S F H) m p0 lm m1 (octets (bytes packet)) at_ →
    Released6 s m released m1 → 2 ≤ released.count.val → ∀ protocol fp,
    IpSpec.walkFrom (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
      at_.nh.val at_.position.val at_.field.val (firstOf at_.order) = .upper protocol fp →
    ∃ s', receive6.Ip.step6 inst s packet at_ released = ok (.Done, s') ∧
      LowerStep bytes s m (.packet6 p0 lm) s'
  problem : ∀ (m1 : IpSpec.Machine) (p0 : List UInt8) (lm : Bool) (packet : B)
    (at_ : receive6.Walking) (released : receive6.Released S),
    Walk6 (conf s.config Q S F H) m p0 lm m1 (octets (bytes packet)) at_ →
    Released6 s m released m1 → 2 ≤ released.count.val → ∀ code pointer exempt,
    IpSpec.walkFrom (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
      at_.nh.val at_.position.val at_.field.val (firstOf at_.order) =
        .problem code pointer exempt →
    ∃ s', receive6.Ip.step6 inst s packet at_ released = ok (.Done, s') ∧
      LowerStep bytes s m (.packet6 p0 lm) s'
  unaligned : ∀ {m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S},
    Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released →
    2 ≤ released.count.val →
    ¬ IpSpec.Aligned (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val) →
    Fragment6Done bytes inst s m p0 lm packet at_ fp field released
  tooLong : ∀ {m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S},
    Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released →
    2 ≤ released.count.val →
    IpSpec.Aligned (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val) →
    65535 < (if IpSpec.fragOffset (octets (bytes packet)) fp.val = 0 then fp.val - 40
      else 0) + (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).finish →
    Fragment6Done bytes inst s m p0 lm packet at_ fp field released
  headless : ∀ {m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S},
    Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released →
    2 ≤ released.count.val →
    IpSpec.Aligned (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val) →
    (if IpSpec.fragOffset (octets (bytes packet)) fp.val = 0 then fp.val - 40 else 0) +
      (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).finish ≤ 65535 →
    IpSpec.fragOffset (octets (bytes packet)) fp.val = 0 →
    IpSpec.fragMore (octets (bytes packet)) fp.val = true →
    IpSpec.headersIncluded (conf s.config Q S F H) (octets (bytes packet))
      at_.limit.val fp.val = false →
    Fragment6Done bytes inst s m p0 lm packet at_ fp field released

/-- The rows of a queueable fragment that fits, has room and meets its held
reassembly cleanly: a codepoint conflict, a reassembly too long when
complete, a fragment kept (`fragment6_keep`), and the open `finish`
(`Fragment6Open`). -/
theorem fragment6_goes_clean {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S}
    (call : Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released)
    (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (fewer : (m1.slots.map (fun e => e.2.fragments.length)).sum + released.count.val ≤
      (m.slots.map (fun e => e.2.fragments.length)).sum)
    (rows : Fragment6Open bytes inst s m)
    (queueable : IpSpec.Queueable (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
      fp.val)
    (fits : IpSpec.Fits6 (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val fp.val)
    (room : IpSpec.Available (conf s.config Q S F H) m1
      (IpSpec.key6 (octets (bytes packet)) fp.val))
    (clean : ∀ r, m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) = some r →
      r.abandoned = false ∧
      (∀ old ∈ r.fragments,
        ¬ IpSpec.Overlap old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val) ∧
        ¬ IpSpec.SameFragment old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)) ∧
      IpSpec.EndFits r.fragments r.last
        (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)) :
    Fragment6Goes bytes inst s m p0 lm packet at_ fp field released := by
  classical
  by_cases compatible : ∃ code, IpSpec.ReassemblyEcn (accumulated6 (conf s.config Q S F H) m1
      (octets (bytes packet)) at_.limit.val fp.val field.val at_.group).fragments code
  · by_cases complete : ∃ n z, IpSpec.Finished (accumulated6 (conf s.config Q S F H) m1
        (octets (bytes packet)) at_.limit.val fp.val field.val at_.group) n z
    · obtain ⟨n, z, done⟩ := complete
      by_cases long : 65535 < z.header.length - 40 + n ∨
          (conf s.config Q S F H).emtu6 < z.header.length + n
      · exact .inl (fragment6_finishTooLong bytes laws call kept queueable fits room clean
          compatible n z done long)
      · exact .inr (rows.finish call fewer queueable fits room clean compatible n z done
          (by omega) (by omega))
    · exact .inl (fragment6_keep bytes laws call kept fewer queueable fits room clean
        compatible fun n z done => complete ⟨n, z, done⟩)
  · exact .inl (fragment6_ecnConflict bytes laws call kept queueable fits clean
      fun code okc => compatible ⟨code, okc⟩)

/-- RFC 8200 4.5, RFC 5722 4, RFC 6946 3: every row of `Receive6` at a
Fragment header, in the order `fragment6` and `queue6` test them, from
their theorems and the open ones. -/
theorem fragment6_goes {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S}
    (call : Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released)
    (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (fewer : (m1.slots.map (fun e => e.2.fragments.length)).sum + released.count.val ≤
      (m.slots.map (fun e => e.2.fragments.length)).sum)
    (rows : Fragment6Open bytes inst s m) (nested : Nested6Open bytes inst s m) :
    Fragment6Goes bytes inst s m p0 lm packet at_ fp field released := by
  classical
  by_cases odd : ¬ IpSpec.Aligned (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)
  · rcases Nat.lt_or_ge released.count.val 2 with small | many
    · exact .inl (fragment6_unaligned bytes laws call small odd)
    · exact .inl (nested.unaligned call many odd)
  have aligned := Classical.not_not.mp odd
  by_cases long : 65535 < (if IpSpec.fragOffset (octets (bytes packet)) fp.val = 0 then
      fp.val - 40 else 0) + (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).finish
  · rcases Nat.lt_or_ge released.count.val 2 with small | many
    · exact .inl (fragment6_tooLong bytes laws call small aligned long)
    · exact .inl (nested.tooLong call many aligned long)
  have short : (if IpSpec.fragOffset (octets (bytes packet)) fp.val = 0 then fp.val - 40
      else 0) + (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).finish ≤ 65535 := by
    omega
  by_cases whole : IpSpec.fragOffset (octets (bytes packet)) fp.val = 0 ∧
      IpSpec.fragMore (octets (bytes packet)) fp.val = false
  · have short' : fp.val - 40 +
        (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).finish ≤ 65535 := by
      simpa [whole.1] using short
    obtain ⟨at', run, -, moved, w'⟩ := fragment6_atomic bytes laws s m m1 p0 lm packet at_ fp
      field released call.walk call.walked whole short'
    exact .inr ⟨packet, at', released, run, ⟨m1, w', call.released, fewer⟩,
      walkMeasure_later moved⟩
  by_cases headless : IpSpec.fragOffset (octets (bytes packet)) fp.val = 0 ∧
      IpSpec.fragMore (octets (bytes packet)) fp.val = true ∧
      IpSpec.headersIncluded (conf s.config Q S F H) (octets (bytes packet))
        at_.limit.val fp.val = false
  · obtain ⟨initial, more, missing⟩ := headless
    rcases Nat.lt_or_ge released.count.val 2 with small | many
    · exact .inl (fragment6_headless bytes laws call small aligned short initial more missing)
    · exact .inl (nested.headless call many aligned short initial more missing)
  have queueable : IpSpec.Queueable (conf s.config Q S F H) (octets (bytes packet))
      at_.limit.val fp.val := by
    refine ⟨aligned, short, fun initial => ?_, whole⟩
    have more : IpSpec.fragMore (octets (bytes packet)) fp.val = true := by
      cases h : IpSpec.fragMore (octets (bytes packet)) fp.val with
      | false => exact absurd ⟨initial, h⟩ whole
      | true => rfl
    cases h : IpSpec.headersIncluded (conf s.config Q S F H) (octets (bytes packet))
        at_.limit.val fp.val with
    | false => exact absurd ⟨initial, more, h⟩ headless
    | true => rfl
  by_cases fits : IpSpec.Fits6 (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
      fp.val
  swap
  · exact .inl (fragment6_oversizeDrop bytes laws call queueable fits)
  cases found : m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) with
  | none =>
    by_cases occupied : (conf s.config Q S F H).slots ≤ m1.slots.length
    · exact .inl (fragment6_full bytes laws call queueable fits found occupied)
    · exact fragment6_goes_clean bytes laws call kept fewer rows queueable fits
        (.inr (by omega)) (fun r h => by rw [found] at h; cases h)
  | some r =>
    by_cases gone : r.abandoned = true
    · exact .inl (fragment6_abandoned bytes laws call queueable fits r found gone)
    have live : r.abandoned = false := by simpa using gone
    by_cases collides :
        (∃ old ∈ r.fragments,
          IpSpec.SameFragment old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)) ∨
        (∃ old ∈ r.fragments,
          IpSpec.Overlap old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val))
    · exact .inl (fragment6_collides bytes laws call kept queueable fits r found live collides)
    have apart : ∀ old ∈ r.fragments,
        ¬ IpSpec.Overlap old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val) ∧
        ¬ IpSpec.SameFragment old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val) :=
      fun old mem => ⟨fun o => collides (.inr ⟨old, mem, o⟩),
        fun same => collides (.inl ⟨old, mem, same⟩)⟩
    by_cases ends : IpSpec.EndFits r.fragments r.last
        (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)
    · exact fragment6_goes_clean bytes laws call kept fewer rows queueable fits
        (.inl (by rw [found]; simp))
        (fun r' h => by
          rw [found] at h
          cases h
          exact ⟨live, apart, ends⟩)
    · exact .inl (fragment6_inconsistentDrop bytes laws call kept queueable fits r found live
        (fun old mem => (apart old mem).1) ends)

/-! ## Every turn of the walk -/

/-- One turn of the walk of an IPv6 packet: `step6` reads the next header
(`walk6`) and takes the row it names: an upper-layer header (`dispatch6`),
a quiet end, a Parameter Problem, or a Fragment header (`fragment6`). -/
theorem step6_goes {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m) (arms : Dispatch6Arms bytes inst s m)
    (rows : Fragment6Open bytes inst s m) (nested : Nested6Open bytes inst s m) :
    Step6Goes bytes inst s m := by
  intro p0 lm packet at_ released ⟨m1, w, rs, fewer⟩
  obtain ⟨sl, hsl, slv⟩ := laws.read packet
  obtain ⟨wk, hwk, wkv⟩ := walk6_spec s.config Q S F H sl at_.limit at_.nh at_.position
    at_.field at_.order
  rw [slv, orderFirst_firstOf] at wkv
  cases wk with
  | Upper protocol position =>
    rcases Nat.lt_or_ge released.count.val 2 with small | many
    · exact .inl (step6_upper bytes laws s m m1 rel p0 lm packet at_ released w rs small _ _
        wkv.symm arms)
    · exact .inl (nested.upper m1 p0 lm packet at_ released w rs many _ _ wkv.symm)
  | NoNext =>
    exact .inl (step6_quiet bytes laws s m m1 rel p0 lm packet at_ released w rs
      (.inl wkv.symm))
  | Discard =>
    exact .inl (step6_quiet bytes laws s m m1 rel p0 lm packet at_ released w rs
      (.inr (.inl wkv.symm)))
  | Truncated =>
    exact .inl (step6_quiet bytes laws s m m1 rel p0 lm packet at_ released w rs
      (.inr (.inr wkv.symm)))
  | Problem code pointer exempt =>
    rcases Nat.lt_or_ge released.count.val 2 with small | many
    · exact .inl (step6_problem bytes laws s m m1 rel p0 lm packet at_ released w rs small _ _ _
        wkv.symm)
    · exact .inl (nested.problem m1 p0 lm packet at_ released w rs many _ _ _ wkv.symm)
  | Fragment position field =>
    have call : Fragment6Call bytes inst s m m1 p0 lm packet at_ position field released :=
      ⟨rel, w, rs, wkv.symm⟩
    have run : receive6.Ip.step6 inst s packet at_ released =
        reassembly6.Ip.fragment6 inst s packet at_ position field released := by
      unfold receive6.Ip.step6
      simp [hsl, hwk]
    unfold StepGoes
    rw [run]
    rcases fragment6_goes bytes laws call kept fewer rows nested with ⟨s', done, low⟩ | again
    · exact .inl ⟨s', done, low⟩
    · exact .inr again

/-! ## The Echo Request arm -/

/-- The Echo Request arm for a packet with a Jumbo Payload (RFC 2675), past
40 + 65,535 octets: open. The reply's data would not fit the engine's
drafts (`OutgoingIn`, `maxDraft`), and the spec keeps it whole; it waits on
I0's ruling (ledger, 12:05). -/
def Echo6Jumbo {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) : Prop :=
  ∀ m1 (released : receive6.Released S), Released6 s m released m1 →
    released.count.val < 2 →
    ∀ (packet : B) (at_ : receive6.Walking) (protocol : U8) (position : Usize),
    Input6 bytes packet at_ position → protocol.val = 58 →
    (∀ spec, IpSpec.ValidIcmp (IpSpec.control6 (octets (bytes packet)) at_.limit.val
      position.val at_.fragmented spec)) →
    byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
      (at_.limit.val - position.val)) 0 = 128 →
    40 + 65535 < at_.limit.val →
    ∃ r s', receive6.Ip.dispatch6 inst s packet at_ protocol position released = ok (r, s') ∧
      Dispatched6 bytes s m1 (octets (bytes packet)) at_.limit.val protocol.val position.val
        at_.fragmented at_.group r s'

/-- The Echo Request arm (`dispatch6_echo6`), with the jumbogram case open
(`Echo6Jumbo`). -/
theorem echo6_arm {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (jumbo : Echo6Jumbo bytes inst s m) :
    Icmp6Arm bytes inst s m (fun b => byteAt b 0 = 128) := by
  intro m1 released rs small packet at_ protocol position inp icmp valid kind
  by_cases long : 40 + 65535 < at_.limit.val
  · exact jumbo m1 released rs small packet at_ protocol position inp icmp valid kind long
  · exact dispatch6_echo6 bytes laws s m m1 rel packet at_ protocol position released rs small
      inp icmp valid kind (by omega)

/-! ## The step theorem, over the open rows -/

/-- `packet6` takes every IPv6 packet and is a spec step, with the Echo
Request to a jumbogram (`Echo6Jumbo`), the Packet Too Big arm (`Icmp6Arm`),
the open row of a Fragment header (`Fragment6Open`) and the turns with two
or more completed reassemblies on the way (`Nested6Open`) taken as given. -/
theorem packet6_refines_of_open {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m) (b : B) (group : Bool)
    (serial : s.next_serial.val + 1 < 2 ^ 64)
    (jumbo6 : Echo6Jumbo bytes inst s m)
    (tooBig6 : Icmp6Arm bytes inst s m (fun b => byteAt b 0 = 2 ∧
      (conf s.config Q S F H).discover6 = true))
    (rows : Fragment6Open bytes inst s m) (nested : Nested6Open bytes inst s m) :
    ∃ s', receive6.Ip.packet6 inst s b group = ok (true, s') ∧
      LowerStep bytes s m (.packet6 (octets (bytes b)) group) s' :=
  packet6_of_steps bytes laws s m rel
    (step6_goes bytes laws s m rel kept
      (dispatch6_arms bytes laws s m rel serial kept.pathNormal
        (echo6_arm bytes laws s m rel jumbo6) tooBig6) rows nested)
    b group

end Packet6

end IpRust

#print axioms IpRust.walkMeasure_later
#print axioms IpRust.walkMeasure_release
#print axioms IpRust.receive6_loop_of
#print axioms IpRust.walk6_start
#print axioms IpRust.packet6_of_steps
#print axioms IpRust.fragment6_goes_clean
#print axioms IpRust.fragment6_goes
#print axioms IpRust.step6_goes
#print axioms IpRust.echo6_arm
#print axioms IpRust.packet6_refines_of_open
