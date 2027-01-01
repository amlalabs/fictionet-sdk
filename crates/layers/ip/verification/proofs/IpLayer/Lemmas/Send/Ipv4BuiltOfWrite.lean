import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Lemmas.Queue.SlotPush
import IpLayer.Lemmas.Reassemble.Drain
import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.SpecFields.StepSend
import IpLayer.Lemmas.SpecFields.HostState
import IpLayer.Lemmas.SpecFields.MaySend
import IpLayer.Lemmas.SpecFields.Whole
import IpLayer.Inv.IpInv
import IpLayer.Lemmas.Queue.SameWay
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Effect.Constants
import Ipv6Walk.Constants
import IpLayer.Top.SameWay
import IpLayer.Top.SendOf
import IpLayer.Lemmas.Options4.Written

/-! # IP send, prepare, emit, unsent, pull, want, wake, max_sizes4, and recoverability

This file: `ipWire_eq_wire`, `payload_max6_spec`, `recOn`, `ipv4_built_of_write`, and more. The invariant is in `Inv/IpInv.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerSend

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-! ## Request reading -/

theorem ipWire_eq_wire (l : List U8) : RfcFormIpReading.ipWire l = wire l := rfl


/-- EMTU_S of a path: the PMTU estimate for IPv6 (RFC 8201), the link MTU for
IPv4 (no RFC 1191 discovery). -/
theorem sendLimit_hostOf (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (st : HostPaths) (k : PathKey) :
    st.sendLimit (hostOf c e4 e6 g4 g6) k =
      if k.ipv6 then st.estimate (hostOf c e4 e6 g4 g6) k else c.mtu.val := by
  unfold HostPaths.sendLimit discovers
  cases k.ipv6 <;> simp [hostOf, RfcFormIpReading.ipHostOf]

theorem sendLimit_cfg6_v4 (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (q : Whole.State) (w : Bytes) :
    q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key4 w) = c.mtu.val := by
  simp [HostPaths.sendLimit, discovers, Whole.key4, Whole.State.cfg6,
    HostConfig.withLinkMtu6, hostOf, RfcFormIpReading.ipHostOf]

/-- IPv6 path estimates allow at least the configured lower bound. The link
and the payload length field separately cap what can be sent now. -/
theorem sendLimit6_bounds {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    (hp : PathsInv c redir st) {k : PathKey} (hk : k.ipv6 = true) :
    min c.mtu.val 1280 ≤ st.sendLimit (hostOf c e4 e6 g4 g6) k ∧
      st.sendLimit (hostOf c e4 e6 g4 g6) k ≤ c.mtu.val := by
  rw [sendLimit_hostOf, ite_eq_left_of_eq_true _ _ (eq_true hk)]
  exact IpLayerPmtu.estimate_bounds _ c.mtu.val rfl hp.2.1 hk

theorem cfg6_pmtuPath6 (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (q : Whole.State) :
    (q.cfg6 (hostOf c e4 e6 g4 g6)).pmtuPath6 = Whole.pmtuPath6For q.pmtu6Slots := by
  change (if q.pmtu6Slots = 61 then RfcFormIpReading.ipPmtuPath6 else _) = _
  by_cases default : q.pmtu6Slots = 61
  · rw [ite_eq_left default, default]
    funext key
    have small : beNat key.destination 0 16 % 61 < 256 :=
      (Nat.mod_lt _ (by decide : 0 < 61)).trans (by decide)
    simp [RfcFormIpReading.ipPmtuPath6, Whole.pmtuPath6For, Whole.pmtuSlotKey6, small]
  · rw [ite_eq_right default]

/-- A path's send limit comes from its configured bucket or the link ceiling. -/
theorem sendLimit6_entry {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} (q : Whole.State) {t : List Pmtu6}
    (ht : t.length = q.pmtu6Slots) (width : q.pmtu6Slots ≤ 256 ^ 16)
    (hst : q.paths.paths = IpLayerPmtu.pmtuPaths t) {k : PathKey} (hk : k.ipv6 = true) :
    let e := IpLayerPmtu.slot t (IpLayerPmtu.slotOf q.pmtu6Slots k.destination)
    q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) k =
      (if e.mtu.val = 0 then (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 else e.mtu.val) := by
  dsimp only
  have discovery : (q.cfg6 (hostOf c e4 e6 g4 g6)).discover6 = true := rfl
  by_cases empty : q.pmtu6Slots = 0
  · have noBuckets : t = [] := List.length_eq_zero_iff.mp (ht.trans empty)
    have noPaths : q.paths.paths = [] := by rw [hst, noBuckets]; rfl
    simp [HostPaths.sendLimit, discovers, hk, discovery, noBuckets, HostPaths.estimate,
      HostPaths.pmtuOf, HostPaths.pathOf, noPaths, firstHopMtu, IpLayerPmtu.slot, IpLayerPmtu.none6]
  · obtain ⟨estimate, limit⟩ := IpLayerPmtu.estimate_entry (q.cfg6 (hostOf c e4 e6 g4 g6))
      (cfg6_pmtuPath6 c e4 e6 g4 g6 q) discovery ht (Nat.pos_of_ne_zero empty) width hst hk
    exact limit.trans estimate

theorem fitsCurrentLink6 {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} {q : Whole.State} {k : PathKey} (hk : k.ipv6 = true) {n : Nat}
    (learned : IpLayerPmtu.PmtuShape c.mtu.val q.paths.paths) (small : n ≤ min c.mtu.val 1280)
    (floor : min c.mtu.val 1280 ≤ (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6)
    (bounded : (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 ≤ c.mtu.val) :
    n ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
      (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) k) := by
  let cfg := q.cfg6 (hostOf c e4 e6 g4 g6)
  have discover : cfg.discover6 = true := rfl
  have limit : q.paths.sendLimit cfg k = q.paths.estimate cfg k := by
    simp [HostPaths.sendLimit, discovers, hk, discover]
  refine Nat.le_min.mpr ⟨small.trans floor, ?_⟩
  rw [limit]
  exact small.trans (IpLayerPmtu.estimate_bounds_effective cfg floor bounded learned hk).1

theorem payloadWithinLinkCap {p cap link path : Nat}
    (hcap : cap = min (link - 40) 65535) (payload : p + 40 = min 65575 (min link path)) :
    p ≤ cap := by omega

/-- On a link that carries IPv6, every IPv6 path takes the payload of the least IPv6 MTU (RFC 8200 5). -/
theorem path6_least {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (pmtu : Pmtu6Related mem s.host q.pmtu6Slots c.mtu.val q.aged q.paths.paths) (pmax : PayloadMax c e4 e6 g4 g6 s q)
    (least : 1280 ≤ c.mtu.val) (d : U128) :
    ∃ path : U32, Host.payload_max6 mem s.host d = ok path ∧ 1240 ≤ path.val := by
  obtain ⟨entries, view, sameCount, _, bounds⟩ := pmtu
  obtain ⟨path, run, value⟩ := IpLayerPmtu.payload_max6_native mem s.host entries view d
  refine ⟨path, run, ?_⟩
  have link := pmax.payload6
  have floor := pmax.mtu6_floor
  split at value
  next holds =>
    have inside : d.val % s.host.path_mtu_entries.2.val < (entries.val.take s.host.path_mtu_entries.2.val).length := by
      by_contra outside
      rw [IpLayerPmtu.slot, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at holds
      exact holds.1 rfl
    rw [sameCount] at bounds
    have := bounds _ (IpLayerPmtu.slot_mem inside) holds.1
    omega
  next => omega

/-- `Host.payload_max6` read at the clock `T` the estimates were last aged to: the least of the
link MTU and the estimate of any IPv6 path to `d`, less the 40-octet header
(RFC 8201 5.4). With nothing learned the estimates read the same at every clock. -/
theorem payload_max6_read
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (pmtu : Pmtu6Related mem s.host q.pmtu6Slots c.mtu.val q.aged q.paths.paths) (pmax : PayloadMax c e4 e6 g4 g6 s q)
    (least : 68 ≤ c.mtu.val)
    (T : U64) (aged : s.host.has_pmtu6 = true → q.aged = T.val)
    (d : U128) (src : List UInt8) (tos : Nat) :
    ∃ r : U32, Host.payload_max6 mem { s.host with now := T } d = ok r ∧
      r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) := by
  obtain ⟨entries, view, sameCount, records, bounds⟩ := pmtu
  let t := entries.val.take s.host.path_mtu_entries.2.val
  have size : t.length = q.pmtu6Slots := by
    simp [t, List.length_take, sameCount, Nat.min_eq_left view.fits]
  have width : q.pmtu6Slots ≤ 256 ^ 16 := by
    have hv := s.host.path_mtu_entries.2.hBounds
    rw [sameCount]
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
  let t' := IpLayerPmtu.held6 T s.host.config.path_mtu_expiry_ms.2 t
  have size' : t'.length = q.pmtu6Slots := by simp [t', IpLayerPmtu.held6_length, size]
  have records' : q.paths.paths = IpLayerPmtu.pmtuPaths t' := by
    cases learned : s.host.has_pmtu6
    · have unlearned : ∀ e ∈ t, e.mtu.val = 0 := fun e he => by
        rw [view.empty learned e he]; rfl
      have h1 : IpLayerPmtu.pmtuPaths (IpLayerPmtu.held6 q.aged s.host.config.path_mtu_expiry_ms.2 t) =
          IpLayerPmtu.pmtuPaths t := IpLayerPmtu.pmtuPaths_held6_of_unlearned t unlearned
      have h2 : IpLayerPmtu.pmtuPaths t' = IpLayerPmtu.pmtuPaths t :=
        IpLayerPmtu.pmtuPaths_held6_of_unlearned t unlearned
      rw [h2, ← h1]
      simpa [t, sameCount] using records
    · simpa [t', t, sameCount, aged learned] using records
  obtain ⟨r, hr, hrv⟩ := IpLayerPmtu.payload_max6_native mem { s.host with now := T } entries view d
  refine ⟨r, hr, ?_⟩
  rw [sendLimit6_entry q size' width records' rfl]
  dsimp only at hrv ⊢
  have hslot := IpLayerPmtu.slotOf_natBytes q.pmtu6Slots d.val (by have := d.hmax; simpa using this)
  rw [hslot, sameCount, IpLayerPmtu.slot_held6]
  have hm2 := pmax.payload6
  have floor := pmax.mtu6_floor
  change r.val = (if IpLayerPmtu.holds6Spec (IpLayerPmtu.slot t (d.val % s.host.path_mtu_entries.2.val))
      T s.host.config.path_mtu_expiry_ms.2
    then min ((IpLayerPmtu.slot t (d.val % s.host.path_mtu_entries.2.val)).mtu.val - 40)
      s.host.payload_max.2.val
    else s.host.payload_max.2.val) at hrv
  by_cases holds : IpLayerPmtu.holds6Spec (IpLayerPmtu.slot t (d.val % s.host.path_mtu_entries.2.val))
      T s.host.config.path_mtu_expiry_ms.2
  · have bounds' : IpLayerPmtu.TableOk c.mtu.val t := by simpa [t, sameCount] using bounds
    have hbound := bounds' _ (IpLayerPmtu.slot_learned holds.1) holds.1
    simp only [holds, ↓reduceIte, holds.1] at hrv ⊢
    omega
  · simp only [holds, ↓reduceIte] at hrv ⊢
    simp only [show IpLayerPmtu.none6.mtu.val = 0 from rfl, ↓reduceIte]
    omega

/-- The same under `IpInv`. -/
theorem payload_max6_at
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (T : U64) (aged : s.host.has_pmtu6 = true → q.aged = T.val)
    (d : U128) (src : List UInt8) (tos : Nat) :
    ∃ r : U32, Host.payload_max6 mem { s.host with now := T } d = ok r ∧
      r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) :=
  payload_max6_read mem c e4 e6 g4 g6 s q hinv.pmtu hinv.pmax
    ((by decide : 68 ≤ 576).trans (hostOf_mtu4_ge_576 hinv.cfgOk).1) T aged d src tos

/-- `Host.payload_max6` under `IpInv` with the estimates aged to the host clock: the least of the
link MTU and the estimate of any IPv6 path to `d`, less the 40-octet header (RFC 8201 5.4). -/
theorem payload_max6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (aged : q.aged = s.host.now.val)
    (d : U128) (src : List UInt8) (tos : Nat) :
    ∃ r : U32, Host.payload_max6 mem s.host d = ok r ∧
      r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) :=
  payload_max6_at mem c e4 e6 g4 g6 s q hinv s.host.now (fun _ => aged) d src tos

theorem hostOf_mdl_pos (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) :
    0 < (hostOf c e4 e6 g4 g6).mdl := by
  simp [hostOf, RfcFormIpReading.ipHostOf]

/-! ## Universal recoverability and finished states -/

/-- The run `l` extended by `ext`, the host's own events at `t` or later, ends in `q'` with nothing owed,
reassembled or held. -/
private structure DrainedOwed (H : Whole.Hosts) (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (Keep : List Whole.Ev → Whole.State → Prop)
    (t : Nat) (l ext : List Whole.Ev) (q' : Whole.State) : Prop where
  runs : IpLayerRuns.Runs H ipChoices (l ++ ext) q'
  keep : Keep (l ++ ext) q'
  on_time : IpLayerRuns.OnTimeLog H ipChoices (l ++ ext)
  own : ∀ e ∈ ext, (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).Own e
  time_ge : ∀ e ∈ ext, ∀ t', (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some t' → t ≤ t'
  owed_nil : q'.owed = []
  reasm_nil : q'.reasm = []
  held_none : q'.held = none

/-- Sending the first owed frame `f` (the rest `rest`) at `t`: a step to `q1` by `.out`, or by `.outTooBig` with the rest of its
datagram, that keeps the drained state's invariants. -/
private structure OwedStep (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (redir : Option (U32 × U32 × U8 × U32)) (t : Nat) (f : StackBoundary.Frame)
    (rest : List StackBoundary.Frame) (q : Whole.State) (ev : Whole.Ev) (q1 : Whole.State) : Prop where
  step : Whole.StepAnyIds4 (hostOf c e4 e6 g4 g6) ipChoices q ev q1
  event_eq : ev = .out t f ∨ ev = .outTooBig t f
  left : q1.owed <:+ rest
  reasm_nil : q1.reasm = []
  held_none : q1.held = none
  paths_inv : PathsInv c redir q1.paths

private theorem drain_owed (H : Whole.Hosts) (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32))
    (Keep : List Whole.Ev → Whole.State → Prop) {P : StackBoundary.Frame → Prop} {t : Nat}
    (keeps : DrainKeeps H (hostOf c e4 e6 g4 g6) ipChoices t P Keep) :
    ∀ (l : List Whole.Ev) (q : Whole.State),
      H.now q = hostOf c e4 e6 g4 g6 →
      IpLayerRuns.Runs H ipChoices l q → Keep l q →
      IpLayerRuns.OnTimeLog H ipChoices l →
      q.reasm = [] → q.held = none → PathsInv c redir q.paths →
      OwedOk c e4 e6 g4 g6 redir q.owed → Whole.SameWay q.owed →
      ∃ ext q', DrainedOwed H c e4 e6 g4 g6 Keep t l ext q' := by
  intro l q hH hrun hkeep hlog hreasm hheld hpaths hok way
  cases hcons : q.owed with
  | nil =>
    exact ⟨[], q,
      { runs := by simpa using hrun, keep := by simpa using hkeep, on_time := by simpa using hlog, own := (fun _ h => by cases h),
        time_ge := (fun _ h => by cases h), owed_nil := hcons, reasm_nil := hreasm, held_none := hheld }⟩
  | cons f rest =>
    have ready := hcons ▸ hok
    have wire_ := ready.wire f List.mem_cons_self
    obtain ⟨hfh, paths', hcache, hpaths', -⟩ := ready.head hpaths
    have hstep_ex : ∃ ev q1, OwedStep c e4 e6 g4 g6 redir t f rest q ev q1 := by
      by_cases his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true
      · by_cases hfit : f.bytes.length ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes))
        · let q1 : Whole.State :=
            { q with owed := rest, paths := paths',
                     sent6 := q.sent6 ++ [(source6 f.bytes, destination6 f.bytes)] }
          refine ⟨.out t f, q1,
              { step := Whole.StepAnyIds4.of_step (Whole.StepOutFacts.step (rest := rest) (paths := paths')
                  { owed_head := hcons, fits_link := ?_, fits_path := ?_, first_hop := hfh,
                    same_way := way, cache := hcache,
                    next_state := (by simp [his6, q1]) }),
                event_eq := Or.inl rfl, left := List.suffix_rfl, reasm_nil := hreasm, held_none := hheld,
                paths_inv := hpaths' }⟩
          · simpa only [his6, ↓reduceIte] using Nat.le_trans hfit (Nat.min_le_left _ _)
          · simpa only [his6, ↓reduceIte] using Nat.le_trans hfit (Nat.min_le_right _ _)
        · -- RFC 8201 4: the frame outgrew its path; it is dropped.
          refine ⟨.outTooBig t f, { q with owed := rest.dropWhile Whole.laterFragment },
              { step := Whole.StepAnyIds4.of_step (Whole.StepOutTooBigFacts.step (rest := rest)
                  { owed_head := hcons, is_ipv6 := his6, too_big := (by omega), state_eq := rfl }),
                event_eq := Or.inr rfl, left := List.dropWhile_suffix _, reasm_nil := hreasm, held_none := hheld,
                paths_inv := hpaths }⟩
      · have his6_f : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false :=
          Bool.eq_false_iff.mpr his6
        have hflen4 : f.bytes.length ≤ c.mtu.val := wire_.fits
        obtain ⟨⟨dg, hdg⟩, _⟩ := wire_.four his6_f
        let added := if dg.header.fragmentOffset.toNat = 0 then [(t, (hostOf c e4 e6 g4 g6).mdl, dg)] else []
        let q1 : Whole.State := { q with owed := rest, paths := paths', sent4 := q.sent4 ++ added }
        refine ⟨.out t f, q1,
            { step := Whole.StepAnyIds4.of_empty (q₁ := { q1 with sent4 := added })
                <| Whole.StepOutFacts.step (rest := rest) (paths := paths')
                { owed_head := hcons, fits_link := ?_, fits_path := ?_, first_hop := hfh,
                  same_way := way, cache := hcache,
                  next_state := ?_ },
              event_eq := Or.inl rfl, left := List.suffix_rfl, reasm_nil := hreasm, held_none := hheld,
              paths_inv := hpaths' }⟩
        · simp [his6_f, hostOf, RfcFormIpReading.ipHostOf, hflen4]
        · simp only [his6_f, Bool.false_eq_true, ↓reduceIte]
          rw [sendLimit_cfg6_v4]; exact hflen4
        · simp only [his6_f, Bool.false_eq_true, ↓reduceIte]
          exact ⟨dg, hdg, Whole.uniqueEach_if (hostOf_mdl_pos c e4 e6 g4 g6), rfl⟩
    obtain ⟨ev, q1, hos⟩ := hstep_ex
    have hstep := hos.step
    have hev := hos.event_eq
    have left := hos.left.trans (List.suffix_cons f rest)
    have shorter : q1.owed.length < q.owed.length := by have := hos.left.length_le; simp only [hcons, List.length_cons]; omega
    have hr1 := hos.reasm_nil
    have hh1 := hos.held_none
    have hp1 := hos.paths_inv
    have hnr : ¬ ev.Reconfig := by rcases hev with rfl | rfl <;> exact id
    have hstep1 : Whole.HostStepAnyIds4 H ipChoices q ev q1 :=
      Whole.StepAnyIds4.host (by rw [hH]; exact hstep) hnr
    have hrun1 : IpLayerRuns.Runs H ipChoices (l ++ [ev]) q1 := Machines.Rfc.Runs.snoc hrun hstep1
    have hkeep1 : Keep (l ++ [ev]) q1 :=
      keeps l q ev q1 hkeep hH (by rcases hev with rfl | rfl <;> trivial) hstep1
        (by rcases hev with rfl | rfl <;> exact fun _ m => absurd m List.not_mem_nil)
    have hH1 : H.now q1 = hostOf c e4 e6 g4 g6 := by
      rw [Whole.stepAnyIds4_now (H := H) hstep (by rcases hev with rfl | rfl <;> exact id)]; exact hH
    have hlog1 : IpLayerRuns.OnTimeLog H ipChoices (l ++ [ev]) :=
      IpLayerRuns.onTimeLog_snoc hlog hrun (fun _ _ ⟨k, r, hm, _⟩ => by
        rw [hreasm] at hm; cases hm)
    obtain ⟨ext, q', hd⟩ :=
      drain_owed H c e4 e6 g4 g6 redir Keep keeps (l ++ [ev]) q1 hH1 hrun1 hkeep1 hlog1 hr1 hh1 hp1 (ready.left left.sublist)
        ((hcons ▸ way).suffix left)
    refine ⟨ev :: ext, q',
      { runs := by simpa [List.append_assoc] using hd.runs
        keep := by simpa [List.append_assoc] using hd.keep
        on_time := by simpa [List.append_assoc] using hd.on_time
        own := ?_, time_ge := ?_
        owed_nil := hd.owed_nil, reasm_nil := hd.reasm_nil, held_none := hd.held_none }⟩
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | hm
      · rcases hev with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · exact hd.own e hm
    · intro e he t' ht'
      simp only [List.mem_cons] at he
      rcases he with rfl | hm
      · rcases hev with rfl | rfl <;>
        · change some t = some t' at ht'
          injection ht' with ht'
          subst ht'; exact le_refl t
      · exact hd.time_ge e hm t' ht'
termination_by _ q => q.owed.length

/-- `Whole.OnTimeLog` of the IP host spec's own time function. -/
abbrev LogOnTime (H : Whole.Hosts) (l : List Whole.Ev) : Prop :=
  IpLayerRuns.OnTimeLog H ipChoices l

/-- In a related state no slot is finished (the finished slot of a run is the held one, and none is held). -/
theorem IpInv0.unfinished
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {q : Whole.State} {H : Whole.Hosts}
    (hrun : IpLayerRuns.Runs H ipChoices l q)
    (hinv : IpInv0 mem c e4 e6 g4 g6 s q) :
    ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z := by
  intro e he ⟨n, z, hf⟩
  have := (IpLayerRuns.specInv_of_runs hrun).2 e.1 e.2 n z he hf
  rw [hinv.heldNone] at this
  simp at this

theorem IpInv.unfinished
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {q : Whole.State} {H : Whole.Hosts}
    (hrun : IpLayerRuns.Runs H ipChoices l q)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z :=
  IpInv0.unfinished hrun hinv.toIpInv0

/-- Timed events set nothing of the host: a run extended by timed events keeps `H.now`. -/
private theorem now_of_timed_ext (H : Whole.Hosts) {ch : Whole.Choices} :
    ∀ (ext : List Whole.Ev) {l : List Whole.Ev} {q q' : Whole.State},
      IpLayerRuns.Runs H ch l q → IpLayerRuns.Runs H ch (l ++ ext) q' →
      (∀ e ∈ ext, ∃ te, (Whole.wholeAnyIds4 H ch).time e = some te) → H.now q' = H.now q := by
  intro ext
  induction ext using List.reverseRecOn with
  | nil =>
    intro l q q' h h' _
    rw [List.append_nil] at h'
    obtain ⟨_, _, hsix, hlb, ht4, hgw⟩ := IpLayerRuns.runs_det_aux h q' h'
    simp only [Whole.Hosts.now, hsix, hlb, ht4, hgw]
  | append_singleton ex0 e ih =>
    intro l q q' h h' hext
    rw [← List.append_assoc] at h'
    obtain ⟨q0, h0, hs0⟩ := IpLayerRuns.runs_snoc_inv h'
    obtain ⟨te, hte⟩ := hext e (by simp)
    have hr : ¬ e.Reconfig := fun hr => by rw [Whole.time_reconfig hr] at hte; cases hte
    have hset : ¬ e.SetsHost := fun hs => by
      cases e <;> first | exact hs.elim | cases hte
    rw [Whole.stepAnyIds4_now (H := H) (hs0.step hr) hset]
    exact ih h h0 (fun e' he' => hext e' (by simp [he']))

/-- **A related state whose reassemblies are not past their deadline at `t` can still be finished from
`t`**: expire the slots earliest deadline first, each at its own deadline (all are at `t` or later),
then send what is owed. What holds at a time and later (`Keep`), and the draining events keep (`DrainKeeps`), holds of
the finished log at some time. -/
theorem drain_of_not_overdue
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l : List Whole.Ev) (q : Whole.State)
    (hH : H.now q = hostOf c e4 e6 g4 g6)
    (hrun : IpLayerRuns.Runs H ipChoices l q)
    (hinv : IpInv0 mem c e4 e6 g4 g6 s q) (hlog : LogOnTime H l) (t : Nat)
    (hno : ¬ q.Overdue t) (Keep : Nat → List Whole.Ev → Whole.State → Prop)
    (keeps : ∀ at_, DrainKeeps H (hostOf c e4 e6 g4 g6) ipChoices at_
      (RestFrameOk c e4 e6 g4 g6 (redirOf s.host)) (Keep at_))
    (later : ∀ {m n : Nat} {l : List Whole.Ev} {q : Whole.State}, m ≤ n → Keep m l q → Keep n l q)
    {now : Nat} (hkeep : Keep now l q) :
    ∃ ext q', (∀ e ∈ ext, (Whole.wholeAnyIds4 H ipChoices).Own e) ∧ (Whole.wholeAnyIds4 H ipChoices).From t ext ∧
      Whole.WholeFinished H ipChoices (l ++ ext) q' ∧ ∃ at_, Keep at_ (l ++ ext) q' := by
  have hunf := hinv.unfinished hrun
  have hdl : ∀ e ∈ q.reasm, t ≤ e.2.deadline := by
    intro e he
    by_contra hlt
    exact hno (Whole.State.OverdueFields.spec (k := e.1) (r := e.2)
      { mem := he, unfinished := hunf e he, past_deadline := by omega })
  obtain ⟨D⟩ :=
    reasm_drain_recoverable_with_owe H (hostOf c e4 e6 g4 g6) ipChoices
      (RestFrameOk c e4 e6 g4 g6 (redirOf s.host)) (Keep now) (keeps now) l q t hinv.heldNone hH hrun hkeep hlog hunf hdl
      (fun k r hm hk => hinv.reasmV4Ok k r hm hk (redirOf s.host) q.paths hinv.paths hinv.redir_usable)
  have hdrain_post := D.post
  have ht_le := hdrain_post.t_le
  have hrun1 := hdrain_post.runs
  have hlog1 := hdrain_post.on_time
  have hio1 := hdrain_post.ext_quiet
  have hadded_ok := hdrain_post.added_ok
  have hreasm1 := hdrain_post.reasm_empty
  have howed1 := hdrain_post.owed_eq
  have hpaths1 := hdrain_post.paths_eq
  have hheld1 := hdrain_post.held_none
  have hok_all : OwedOk c e4 e6 g4 g6 (redirOf s.host) D.q'.owed := howed1 ▸ hinv.owedOk.append hinv.paths fun f h =>
      (hadded_ok f h).1
  have way : Whole.SameWay D.q'.owed := howed1 ▸ hinv.owed.sameWay.append_whole fun f h => (hadded_ok f h).2.2
  obtain ⟨ext2, q2, hd2⟩ :=
    drain_owed H c e4 e6 g4 g6 (redirOf s.host) (Keep (max D.T now)) (keeps _) (l ++ D.ext) D.q'
      (by
        rw [now_of_timed_ext H D.ext hrun hrun1 (fun e he => by
          obtain ⟨te, htm, _⟩ := (hio1 e he).timed; exact ⟨te, htm⟩)]
        exact hH) hrun1 (later (Nat.le_max_right _ _) hdrain_post.keep) hlog1 hreasm1 hheld1
      (by rw [hpaths1]; exact hinv.paths) hok_all way
  refine ⟨D.ext ++ ext2, q2, ?_, ?_,
    { runs := by simpa [List.append_assoc] using hd2.runs, owed_nil := hd2.owed_nil,
      reasm_nil := hd2.reasm_nil, held_none := hd2.held_none,
      on_time := by rw [← List.append_assoc]; exact hd2.on_time },
    _, by rw [← List.append_assoc]; exact hd2.keep⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact ⟨(hio1 e h1).below_nil, (hio1 e h1).above_nil⟩
    · exact hd2.own e h2
  · intro e he t0 ht0
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨te, htm, hle, _⟩ := (hio1 e h1).timed
      rw [show (Whole.wholeAnyIds4 H ipChoices).time e = _ from htm, Option.some.injEq] at ht0
      omega
    · exact (ht_le.trans (Nat.le_max_left _ _)).trans (hd2.time_ge e h2 t0 ht0)

/-- A related state whose reassemblies are not past their deadline at `t` can still be finished from
`t` (`drain_of_not_overdue`). -/
theorem recoverable_of_not_overdue
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l : List Whole.Ev) (q : Whole.State)
    (hH : H.now q = hostOf c e4 e6 g4 g6)
    (hrun : IpLayerRuns.Runs H ipChoices l q)
    (hinv : IpInv0 mem c e4 e6 g4 g6 s q) (hlog : LogOnTime H l) (t : Nat)
    (hno : ¬ q.Overdue t) :
    (Whole.wholeAnyIds4 H ipChoices).Recoverable l t := by
  obtain ⟨ext, q', own, from', fin, -⟩ := drain_of_not_overdue mem H c e4 e6 g4 g6 s l q hH hrun hinv hlog t
    hno (fun _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ => id) (now := 0) trivial
  exact ⟨ext, own, from', fin.finished⟩

/-- **Conversely**, a log that can still be finished from `t` kept its deadlines, and no unfinished reassembly of
the table is past its deadline at `t`: an overdue unfinished slot that is `Sound` has no reason for an untimed
drop, so it could leave only by a timed `expireReasm`, at a time `≥ t`, which `OnTimeLog` forbids. -/
theorem not_overdue_of_recoverable_sound (H : Whole.Hosts)
    (l : List Whole.Ev) (q : Whole.State)
    (hrun : IpLayerRuns.Runs H ipChoices l q)
    (hsound : ∀ k r, (k, r) ∈ q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r) (t : Nat)
    (hrec : (Whole.wholeAnyIds4 H ipChoices).Recoverable l t) :
    LogOnTime H l ∧ ¬ q.Overdue t := by
  obtain ⟨ext, _, hfrom, hfin⟩ := hrec
  obtain ⟨qf, hfin⟩ := Whole.whole_finished_fields hfin
  have hrunf := hfin.runs
  have hreasmf := hfin.reasm_nil
  have hlogf := hfin.on_time
  refine ⟨IpLayerRuns.onTimeLog_prefix hlogf, ?_⟩
  intro hov
  obtain ⟨k, r, hov⟩ := hov.fields
  have hm := hov.mem
  have hun := hov.unfinished
  have hlate := hov.past_deadline
  have hkey : ∀ (ex : List Whole.Ev), (∃ rest, ext = ex ++ rest) → ∀ q',
      IpLayerRuns.Runs H ipChoices (l ++ ex) q' →
      (k, r) ∈ q'.reasm := by
    intro ex
    induction ex using List.reverseRecOn with
    | nil =>
      intro _ q' h'
      rw [List.append_nil] at h'
      rw [← (IpLayerRuns.runs_det hrun h').1]
      exact hm
    | append_singleton ex0 e ih =>
      intro ⟨rest, hext⟩ q' h'
      rw [← List.append_assoc] at h'
      obtain ⟨q0, h0, hs0⟩ := IpLayerRuns.runs_snoc_inv h'
      have hk0 := ih ⟨e :: rest, by rw [hext]; simp⟩ q0 h0
      by_cases hr : e.Reconfig
      · rw [(hs0.reconfig_frame hr).1]; exact hk0
      · refine IpLayerRuns.stepAnyIds4_keeps_entry (IpLayerRuns.specInv_of_runs h0) (hs0.step hr)
          hk0 hun (hsound k r hm hun) ?_
          (fun te hte => hfrom e (by rw [hext]; simp) te hte)
          (fun te hte hov => hlogf (l ++ ex0) e rest q0 te (by rw [hext]; simp) h0 hte hov)
        exact hlate
  have := hkey ext ⟨[], by simp⟩ qf hrunf
  rw [hreasmf] at this
  cases this

/-- The `OnTime` obligation of a call whose events `es` are at `c` or untimed, from the state `(l, q0)`, whose
unfinished reassemblies are sound, to the related state `(l ++ es, q)`. -/
theorem onTime_of_runs_sound
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l es : List Whole.Ev) (q0 q : Whole.State)
    (hrun0 : IpLayerRuns.Runs H ipChoices l q0)
    (hsound0 : ∀ k r, (k, r) ∈ q0.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hH : H.now q = hostOf c e4 e6 g4 g6)
    (hrun : IpLayerRuns.Runs H ipChoices (l ++ es) q)
    (hinv : IpInv0 mem c e4 e6 g4 g6 s q) (t : Nat)
    (hat : (Whole.wholeAnyIds4 H ipChoices).At t es) :
    Machines.Calls.OnTime (Whole.wholeAnyIds4 H ipChoices) l es t t := by
  intro hrec
  obtain ⟨hlog, hno⟩ := not_overdue_of_recoverable_sound H l q0 hrun0 hsound0 t hrec
  obtain ⟨hlog', hno'⟩ := IpLayerRuns.onTime_extend hrun0 hrun hlog hno
    (fun e he => by
      cases hte : (Whole.wholeAnyIds4 H ipChoices).time e with
      | none => exact Or.inl rfl
      | some te => exact Or.inr (by rw [hat e he te hte]))
  exact recoverable_of_not_overdue mem H c e4 e6 g4 g6 s (l ++ es) q hH hrun hinv hlog' t hno'

/-! ## Building IPv4 & IPv6 packets for `Ipv4Built`, `Ipv6Built`, and `SendResultUp` -/

/-- Construct a valid `Slice U8` of `n` zero bytes plus `pay` (when `n + pay.length ≤ Usize.max`). -/
def mkBuf (n : Nat) (pay : List UInt8) (h : n + pay.length ≤ Usize.max) : Slice U8 :=
  let l : List U8 := List.replicate n 0#u8 ++ pay.map (fun b => UScalar.mk (ty := .U8) b.toBitVec)
  Slice.from l (by simp only [l, List.length_append, List.length_replicate, List.length_map]; exact h)

theorem mkBuf_length (n : Nat) (pay : List UInt8) (h : n + pay.length ≤ Usize.max) :
    (mkBuf n pay h).length = n + pay.length := by
  simp [mkBuf, Slice.length]

theorem mkBuf_drop (n : Nat) (pay : List UInt8) (h : n + pay.length ≤ Usize.max) :
    (wire (mkBuf n pay h).val).drop n = pay := by
  apply List.ext_getElem
  · simp [mkBuf, wire]
  · intro i h1 h2
    simp only [mkBuf, Slice.from_val, wire, List.map_append, List.getElem_drop,
      List.getElem_append_right (by simp : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) (List.replicate n 0#u8)).length ≤ n + i),
      List.length_map, List.length_replicate, Nat.add_sub_cancel_left, List.getElem_map]

private theorem requestOptions4_nil : requestOptions4 [] = some [] := by
  unfold requestOptions4
  have hf : frameIpv4Options 20 [] = { items := [], error := none, padStart := 20, padding := [] } := by
    simp [frameIpv4Options]
  rw [hf]
  rfl

private theorem originatedOptions_nil (me : BitVec 32) (clockMs : Nat) :
    ∃ time, Ipv4OriginatedOptions me clockMs time [] [] :=
  ⟨none, (fun _ h => by cases h), rfl, (fun _ _ _ h _ => by cases h)⟩

private theorem natBytes16_take13 (x : Nat) : (natBytes 16 x).take 13 = natBytes 13 (x / 2 ^ 24) := by
  rw [show (16 : Nat) = 13 + 1 + 1 + 1 from rfl, natBytes_succ, natBytes_succ, natBytes_succ]
  simp only [List.append_assoc]
  rw [List.take_left' (length_natBytes _ _), Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  norm_num

private theorem solicitedNode6_natBytes (x : Nat) (hx : x < 2 ^ 128) :
    solicitedNode6 (natBytes 16 x) = decide (x / 2 ^ 24 = SOLICITED_NODE_PREFIX.val) := by
  have hc : ([0xff, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x01, 0xff] : List UInt8) =
      natBytes 13 SOLICITED_NODE_PREFIX.val := by
    rw [IpEffect.SOLICITED_NODE_PREFIX_eq]; decide
  unfold solicitedNode6
  rw [natBytes16_take13, hc, length_natBytes]
  simp only [beq_self_eq_true, Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    exact natBytes_inj 13 _ _ (by simp; omega)
      (by have := SOLICITED_NODE_PREFIX.hmax; rw [IpEffect.SOLICITED_NODE_PREFIX_eq]; decide) h
  · intro h; rw [h]

private theorem allRouters6_natBytes (x : Nat) (hx : x < 2 ^ 128) :
    (natBytes 16 x == allRouters6) = decide (x = ALL_ROUTERS6.val) := by
  have hc : allRouters6 = natBytes 16 ALL_ROUTERS6.val := by
    unfold allRouters6
    rw [IpEffect.ALL_ROUTERS6_eq]; decide
  rw [hc]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; exact natBytes16_inj _ _ hx (by rw [IpEffect.ALL_ROUTERS6_eq]; decide) h
  · intro h; rw [h]

/-- `Initialization6Send` reads no payload. -/
theorem init6_payload (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (p p' : List UInt8) :
    Initialization6Send (sendOf rq p) = Initialization6Send (sendOf rq p') := rfl

/-- The native IPv6 initialization test (`initialization6`) answers the spec's
`Initialization6Send` for the same request: an initializing ICMPv6 datagram with Hop Limit
255 to a solicited-node group or to all-routers. -/
theorem initialization6_eq (rq r : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (da : Std.Array U8 16#usize) (pay : List UInt8)
    (hdst : rq.destination = .V6 da) (hinit : r.initializing = rq.initializing)
    (hproto : r.protocol = rq.protocol) (hhop : r.hop_limit = rq.hop_limit) :
    initialization6 r (core.num.U128.from_be_bytes da) =
      ok (Initialization6Send (sendOf rq pay)) := by
  obtain ⟨d24, hd24, hd24v⟩ := ok_of_spec (show core.num.U128.from_be_bytes da >>> 24#i32
      ⦃ x => x.val = (core.num.U128.from_be_bytes da).val / 2 ^ 24 ⦄ by
    step as ⟨x, hx, _⟩; rw [hx, Nat.shiftRight_eq_div_pow])
  have hdw : (sendOf rq pay).destination = natBytes 16 (core.num.U128.from_be_bytes da).val := by
    simp only [sendOf, RfcFormIpReading.ipSendOf, hdst, RfcFormIpReading.ipAddrOf, ipWire_eq_wire]
    exact (u128_from_be_bytes_wire da).symm
  have hlt := u128_lt (core.num.U128.from_be_bytes da)
  unfold initialization6 Initialization6Send
  rw [hd24, bind_ok, hdw, solicitedNode6_natBytes _ hlt, allRouters6_natBytes _ hlt, hinit, hproto, hhop]
  simp only [sendOf, RfcFormIpReading.ipSendOf]
  have hp : decide (rq.protocol = fictionet_proto_ip.ipv6.ICMPV6) = (rq.protocol.val == 58) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    rw [ProtoIp.ipv6_ICMPV6_eq]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq h
  have hs : decide (d24 = SOLICITED_NODE_PREFIX) =
      decide ((core.num.U128.from_be_bytes da).val / 2 ^ 24 = SOLICITED_NODE_PREFIX.val) := by
    rw [← hd24v]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
  have ha : decide (core.num.U128.from_be_bytes da = ALL_ROUTERS6) =
      decide ((core.num.U128.from_be_bytes da).val = ALL_ROUTERS6.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
  cases hh : rq.hop_limit with
  | none => simp [hp]
  | some h =>
    simp only [hp, hs, ha, Option.map_some]
    split
    · simp only [bind_ok]; rfl
    · rename_i hne
      have hb : (some h.val == some 255) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
        intro e; exact hne (UScalar.eq_of_val_eq e)
      simp only [bind_ok, Bool.and_false, Bool.false_and]
      simp [hb]

/-- IP writes the request's header into `out`, takes its options in at `now`, and has `out'`, the encoding of the
IPv4 datagram `dg` that the spec builds from the request and the unit behind the 20 octets of the plain header. -/
structure Ipv4BuiltOfWrite (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (s d : Std.Array U8 4#usize)
    (out : Slice U8) (clockMs : Nat) (out' : Slice U8) (dg : Ipv4Datagram)
    (floorHeld : Bool := false) (identification : U16 := 0#u16) (now : U64 := 0#u64) : Prop where
  write_eq : IpLayerTop.Ipv4Written rq.options now
      { tos := rq.tos, identification,
        dont_fragment := (sendOf rq (wire (out.val.drop 20))).df4 floorHeld,
        ttl := rq.hop_limit.getD c.hop_limit, protocol := rq.protocol,
        source := core.num.U32.from_be_bytes s, destination := core.num.U32.from_be_bytes d } out out'
  length_eq : out'.length = out.length
  drop_eq : out'.val.drop (20 + rq.options.len.val) = out.val.drop (20 + rq.options.len.val)
  encodes : Ipv4Encodes dg (wire out'.val)
  total_length : dg.header.totalLength.toNat = out.length
  tos_eq : dg.header.tos.toNat = rq.tos.val
  identification_eq : dg.header.identification.toNat = identification.val
  key_eq : Ipv4IdKey dg =
    ((core.num.U32.from_be_bytes s).val, (core.num.U32.from_be_bytes d).val, rq.protocol.val)
  df_eq : dg.header.df = (sendOf rq (wire (out.val.drop 20))).df4 floorHeld
  atomic : (sendOf rq (wire (out.val.drop 20))).df4 floorHeld = true → Ipv4Atomic dg
  built : Ipv4Built (hostOf c e4 e6 g4 g6) clockMs (sendOf rq (wire (out.val.drop 20))) dg
    (floorHeld := floorHeld)

/-- The packet without options. -/
private theorem bare_of_write (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128)
    (he4_ok : ∀ e ∈ e4, Addr4Ok e4 e)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (s d : Std.Array U8 4#usize)
    (out : Slice U8) (clockMs : Nat)
    (hsrc_eq : rq.source = .V4 s) (hdst_eq : rq.destination = .V4 d)
    (h20 : 20 ≤ out.length) (hmax : out.length ≤ 65535)
    (httl : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (hsrc_ok : ((core.num.U32.from_be_bytes s).val / 2 ^ 24 = 0 ∧ rq.initializing = true ∧
        rq.protocol.val = 17 ∧ (core.num.U32.from_be_bytes s).val = 0 ∧
        (core.num.U32.from_be_bytes d).val = 4294967295) ∨
      ((core.num.U32.from_be_bytes s).val / 2 ^ 24 ≠ 0 ∧
        e4.any (fun e => e.address == core.num.U32.from_be_bytes s) = true))
    (hdst_nz : (core.num.U32.from_be_bytes d).val / 2 ^ 24 ≠ 0)
    (hdst_nlb : (core.num.U32.from_be_bytes d).val / 2 ^ 24 ≠ 127)
    (floorHeld : Bool := false) (identification : U16 := 0#u16) (now : U64 := 0#u64)
    (bare : Whole.optionsLength rq.options.len.val (wire (out.val.drop 20)) = 0) :
    ∃ out' dg, Ipv4BuiltOfWrite c e4 e6 g4 g6 rq s d out clockMs out' dg floorHeld identification now := by
  let o : fictionet_proto_ip.ipv4.Outgoing :=
    { tos := rq.tos, identification,
        dont_fragment := (sendOf rq (wire (out.val.drop 20))).df4 floorHeld,
      ttl := rq.hop_limit.getD c.hop_limit, protocol := rq.protocol,
      source := core.num.U32.from_be_bytes s, destination := core.num.U32.from_be_bytes d }
  obtain ⟨⟨flag, out'⟩, hw, hspec⟩ := ok_of_spec (Ipv4Write.ipv4_header_write out o)
  have hflag : flag = true := by
    cases flag with
    | true => rfl
    | false => exact absurd ⟨h20, hmax⟩ hspec.2
  subst hflag
  obtain ⟨_, _, hlen', hdrop_w, dg, henc, _, htot, htos, hid, _, hdf, hmf, hfo, httl', hproto,
    hsrc_n, hdst_n, hopts, hpay⟩ := hspec
  dsimp only [o] at hsrc_n hdst_n httl' htos hproto hid hdf
  have hdrop_u8 : out'.val.drop 20 = out.val.drop 20 := by
    obtain ⟨⟨fl2, o2⟩, hw2, hfl2, _, t1, t0, i1, i0, f1, f0, c0, c1, S, D, hval2, _, _, _, hS, hD, _⟩ :=
      ok_of_spec (Ipv4Write.write_spec out o h20 hmax)
    rw [hw] at hw2
    simp only [ok.injEq, Prod.mk.injEq] at hw2
    obtain ⟨_, rfl⟩ := hw2
    rw [hval2, List.drop_left' (by simp [Ipv4Encode.hdrList, hS, hD])]
  set src32 := core.num.U32.from_be_bytes s
  set dst32 := core.num.U32.from_be_bytes d
  have hdg_src : dg.header.src = addr4 (wire s.val) := by
    rw [← u32_from_be_bytes_wire s, addr4_natBytes]
    exact BitVec.eq_of_toNat_eq hsrc_n
  have hdg_dst : dg.header.dst = addr4 (wire d.val) := by
    rw [← u32_from_be_bytes_wire d, addr4_natBytes]
    exact BitVec.eq_of_toNat_eq hdst_n
  have httl_eq : (rq.hop_limit.getD c.hop_limit).val =
      (rq.hop_limit.map (·.val)).getD (hostOf c e4 e6 g4 g6).defaultTtl := by
    cases rq.hop_limit <;> simp [hostOf, RfcFormIpReading.ipHostOf]
  have hmay : Ipv4HostMaySend (hostAddresses (hostOf c e4 e6 g4 g6)) rq.initializing
      true false dg := by
    refine Ipv4HostMaySendFields.spec
        { ttl_ne := (by omega), source_ok := ?_, dest_not_this_network := ?_, loopback_off_network := ?_,
          link_broadcast_ok := (fun h => Bool.noConfusion h) }
    · rcases hsrc_ok with ⟨_, hinit, hudp, hs0, hdmax⟩ | ⟨hsnz, hheld⟩
      · right
        refine ⟨hinit, by rw [hsrc_n]; exact hs0, ?_, by rw [hproto]; exact hudp⟩
        unfold v4IsLimitedBroadcast
        rw [hdst_n, hdmax]; rfl
      · left
        have hheld' : ∃ e ∈ e4, e.address = src32 := by
          simpa [List.any_eq_true, beq_iff_eq] using hheld
        obtain ⟨e, he, haddr⟩ := hheld'
        have he4 := he4_ok e he
        have he0 := he4.net_ne_zero; have he127 := he4.net_ne_loopback
        have he224 := he4.net_below_multicast; have henb := he4.not_directed
        have hloc : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 src32.val) = true := by
          rw [hostOf_local4]; simp only [List.any_eq_true, beq_iff_eq]
          exact ⟨e, he, by rw [haddr]⟩
        have hnb : (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 src32.val) = false := by
          rw [hostOf_broadcast4, List.any_eq_false]
          intro f hf
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and]
          intro hlt31 hnb_eq
          have hval_eq := natBytes4_inj src32.val (directed f).toNat (u32_lt _) (BitVec.isLt _) hnb_eq
          exact henb f hf hlt31 (by rw [haddr, hval_eq])
        have hnat_eq : natBytes 4 dg.header.src.toNat = natBytes 4 src32.val := by rw [hsrc_n]
        have hs224 : src32.val / 16777216 < 224 := by rw [← haddr]; exact he224
        refine ⟨by simp only [hostAddresses, hnat_eq, hloc], ?_, ?_, ?_, ?_⟩
        · unfold v4IsThisNetwork; rw [hsrc_n]; omega
        · unfold v4IsLimitedBroadcast; rw [hsrc_n]; omega
        · simp only [hostAddresses, hnat_eq, hnb]; decide
        · unfold v4IsMulticast; rw [hsrc_n]; omega
    · unfold v4IsThisNetwork; rw [hdst_n]; omega
    · intro _
      refine ⟨?_, ?_⟩
      · unfold v4IsLoopback
        rw [hsrc_n]
        rcases hsrc_ok with ⟨hs0, _⟩ | ⟨_, hheld⟩
        · omega
        · have hheld' : ∃ e ∈ e4, e.address = src32 := by
            simpa [List.any_eq_true, beq_iff_eq] using hheld
          obtain ⟨e, he, haddr⟩ := hheld'
          have h127 := (he4_ok e he).net_ne_loopback
          rw [haddr] at h127; omega
      · unfold v4IsLoopback; rw [hdst_n]; omega
  obtain ⟨time, horig⟩ := originatedOptions_nil (addr4 (wire s.val)) clockMs
  have hbuilt : Ipv4Built (hostOf c e4 e6 g4 g6) clockMs (sendOf rq (wire (out.val.drop 20))) dg
      (floorHeld := floorHeld) := by
    have hs_len : (wire s.val).length = 4 := by rw [wire_length]; exact s.property
    have hd_len : (wire d.val).length = 4 := by rw [wire_length]; exact d.property
    rw [sendOf_bare bare]
    refine Ipv4BuiltFields.spec
        { ipv4 := (by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq]),
          source_len := (by simp [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf]; exact hs_len),
          destination_len := (by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf]; exact hd_len),
          src_eq := (by simp [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf]; exact hdg_src),
          dst_eq := (by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf]; exact hdg_dst),
          protocol_eq := (by simp [sendOf, RfcFormIpReading.ipSendOf, hproto]),
          tos_eq := (by simp [sendOf, RfcFormIpReading.ipSendOf, htos]),
          ttl_eq := (by simp [sendOf, RfcFormIpReading.ipSendOf, httl', httl_eq]),
          df_honored := hdf, mf_clear := hmf, offset_zero := hfo,
          payload_eq := (by simp [sendOf, RfcFormIpReading.ipSendOf, hpay, wire_eq]),
          total_length := by
            have size := sendOf_length rq (wire (out.val.drop 20))
            have unit : (wire (out.val.drop 20)).length = out.length - 20 := by simp
            rw [sendOf_bare bare] at size
            omega
          options := ⟨[], time, by simpa [sendOf, RfcFormIpReading.ipSendOf, Whole.optionsTaken] using requestOptions4_nil,
        by simp [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf, hopts]; exact horig⟩,
          encodes := ⟨wire out'.val, henc⟩,
          may_send := (by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq]; exact hmay) }
  exact ⟨out', dg,
    { write_eq := ⟨out', hw, IpLayerOptions.withOptions_left now hw h20 hmax bare⟩, length_eq := hlen',
      drop_eq := by simpa only [List.drop_drop] using congrArg (List.drop rq.options.len.val) hdrop_u8, encodes := henc, total_length := htot,
      tos_eq := htos, identification_eq := hid,
      key_eq := by simp only [Ipv4IdKey, hsrc_n, hdst_n, hproto, src32, dst32],
      df_eq := hdf, atomic := fun h => ⟨hdf.trans h, hmf, hfo⟩, built := hbuilt }⟩

/-- Writing the selected DF bit and identification into `out`, and taking the options in, builds an IPv4 datagram. -/
theorem ipv4_built_of_write (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128)
    (he4_ok : ∀ e ∈ e4, Addr4Ok e4 e)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (s d : Std.Array U8 4#usize)
    (out : Slice U8) (clockMs : Nat)
    (hsrc_eq : rq.source = .V4 s) (hdst_eq : rq.destination = .V4 d)
    (h20 : 20 ≤ out.length) (hmax : out.length ≤ 65535)
    (httl : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (hsrc_ok : ((core.num.U32.from_be_bytes s).val / 2 ^ 24 = 0 ∧ rq.initializing = true ∧
        rq.protocol.val = 17 ∧ (core.num.U32.from_be_bytes s).val = 0 ∧
        (core.num.U32.from_be_bytes d).val = 4294967295) ∨
      ((core.num.U32.from_be_bytes s).val / 2 ^ 24 ≠ 0 ∧
        e4.any (fun e => e.address == core.num.U32.from_be_bytes s) = true))
    (hdst_nz : (core.num.U32.from_be_bytes d).val / 2 ^ 24 ≠ 0)
    (hdst_nlb : (core.num.U32.from_be_bytes d).val / 2 ^ 24 ≠ 127)
    (floorHeld : Bool := false) (identification : U16 := 0#u16) (now : U64 := 0#u64) :
    ∃ out' dg, Ipv4BuiltOfWrite c e4 e6 g4 g6 rq s d out clockMs out' dg floorHeld identification now := by
  by_cases bare : Whole.optionsLength rq.options.len.val (wire (out.val.drop 20)) = 0
  · exact bare_of_write c e4 e6 g4 g6 he4_ok rq s d out clockMs hsrc_eq hdst_eq h20 hmax httl hsrc_ok hdst_nz hdst_nlb
      floorHeld identification now bare
  obtain ⟨words, short, inside⟩ := IpLayerOptions.optionsLength_held bare
  rw [wire_length] at inside
  have takes : Whole.optionsLength rq.options.len.val (wire (out.val.drop 20)) = rq.options.len.val :=
    ite_eq_left ⟨words, short, by simpa using inside⟩
  have size : out.val.length = out.length := rfl
  -- The datagram that carries only what stands behind the options.
  let alone : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading := { rq with options := { len := 0#u8 } }
  let rest := mkBuf 20 (wire ((out.val.drop 20).drop rq.options.len.val)) (by simp; scalar_tac)
  have behind : wire (rest.val.drop 20) = wire ((out.val.drop 20).drop rq.options.len.val) := by
    rw [wire_drop]; exact mkBuf_drop 20 _ _
  obtain ⟨_, d₀, plain₀⟩ := bare_of_write c e4 e6 g4 g6 he4_ok alone s d rest clockMs hsrc_eq hdst_eq
    (by rw [mkBuf_length]; omega) (by rw [mkBuf_length]; simp; omega) httl hsrc_ok hdst_nz hdst_nlb floorHeld
    identification now (by simp [alone, Whole.optionsLength])
  have built₀ : Ipv4Built (hostOf c e4 e6 g4 g6) clockMs
      { sendOf rq [] with payload := wire ((out.val.drop 20).drop rq.options.len.val) } d₀ floorHeld := by
    have := plain₀.built
    rwa [behind, sendOf_bare (by simp [alone, Whole.optionsLength]), show sendOf alone [] = sendOf rq [] by
      simp [alone, sendOf, RfcFormIpReading.ipSendOf]] at this
  have fields₀ := built₀.fields
  have address (a : Std.Array U8 4#usize) : addr4 (wire a.val) = (core.num.U32.from_be_bytes a).bv := by
    rw [← u32_from_be_bytes_wire, addr4_natBytes]
  obtain ⟨⟨flag, plain⟩, write, wrote⟩ := ok_of_spec (Ipv4Write.ipv4_header_write out
    { tos := rq.tos, identification, dont_fragment := (sendOf rq (wire (out.val.drop 20))).df4 floorHeld,
      ttl := rq.hop_limit.getD c.hop_limit, protocol := rq.protocol, source := core.num.U32.from_be_bytes s,
      destination := core.num.U32.from_be_bytes d })
  obtain rfl : flag = true := by
    cases flag with
    | true => rfl
    | false => exact absurd ⟨h20, hmax⟩ wrote.2
  obtain ⟨h, is, fields⟩ := IpLayerOptions.written_header write h20 hmax
  have length : plain.val.length = out.val.length := by simp [is]; omega
  have ttl : (rq.hop_limit.getD c.hop_limit).val = (rq.hop_limit.map (·.val)).getD c.hop_limit.val := by
    cases rq.hop_limit <;> rfl
  have count : (UScalar.cast .Usize rq.options.len : Usize).val = rq.options.len.val := by simp
  obtain ⟨out', took, same, kept, dg, encodes, ⟨_, of₀, of_⟩, built⟩ := ok_of_spec (IpEffect.take_in_spec
    (count := UScalar.cast .Usize rq.options.len) now is (by omega)
    (fun payload stop size => fields plain₀.tos_eq plain₀.identification_eq plain₀.df_eq fields₀.mf_clear
      fields₀.offset_zero (fields₀.ttl_eq.trans ttl.symm) fields₀.protocol_eq
      (fields₀.src_eq.trans (by simp [RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire, address]))
      (fields₀.dst_eq.trans (by simp [RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire, address]))
      payload stop (by rw [size, count, fields₀.payload_eq]; exact ((wire_length _).trans List.length_drop).symm))
    ⟨fields₀.mf_clear, fields₀.offset_zero⟩ (by rwa [count]) (by rwa [count]) (by rwa [count]) (by rw [count, fields₀.payload_eq]))
  replace built := built built₀
  rw [count] at kept built
  replace built : Ipv4Built (hostOf c e4 e6 g4 g6) clockMs (sendOf rq (wire (out.val.drop 20))) dg floorHeld := by
    convert built using 1
    simp [sendOf, RfcFormIpReading.ipSendOf, takes, hdst_eq, -wire_drop, ← wire_take, -List.drop_drop]
    exact (wire_drop _ _).symm
  have fields := built.fields
  have length_eq : out'.length = out.length := same.trans length
  exact ⟨out', dg,
    { write_eq := ⟨plain, write, (ite_eq_right fun none => bare (by simp [none, Whole.optionsLength])).trans took⟩
      length_eq, drop_eq := by rw [kept, List.drop_drop]
      encodes, total_length := by rw [(Witness.size_of_encodes encodes).1, wire_length]; exact length_eq
      tos_eq := fields.tos_eq, identification_eq := of_.identification.symm.trans (of₀.identification.trans plain₀.identification_eq)
      key_eq := by
        rw [← plain₀.key_eq]
        simp only [Ipv4IdKey, fields.src_eq, fields.dst_eq, fields.protocol_eq, fields₀.src_eq, fields₀.dst_eq,
          fields₀.protocol_eq]
        rfl
      df_eq := fields.df_honored, atomic := fun df => ⟨fields.df_honored.trans df, fields.mf_clear, fields.offset_zero⟩
      built }⟩

end IpLayerSend
