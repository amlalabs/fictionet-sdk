import Ipv6Upper
import IpLayer.Lemmas.V6.Base.WalkChainEqWalkAux
import IpLayer.Lemmas.V6.Send.HostSameCore
import IpLayer.Lemmas.SpecFields.Ipv6Codec
import IpLayer.Inv.IpInv.FrameTactic

/-! # A Packet Too Big lowers the PMTU of its path (`v6.too_big`, RFC 8201 4)

* `too_big_spec`: for a Packet Too Big reporting `mtu` whose message quotes `q0`,
  `v6.too_big` changes nothing for a report below 1280 octets or a quote with no
  upper layer, and otherwise sets the entry of `q0`'s path; the change, read as
  `rfc/ip`'s PMTU records, is the one `TooBigReceived6` allows;
* `hostSameCore_pmtu`, `pathsInv_with_pmtu`, `ipInv_with_pmtu`: the invariants hold
  after the entries change with the records. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `HostSameCore` holds with the Path MTU entries put back. -/
theorem hostSameCore_pmtu
    {h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (hs : HostSameCore h1 h2) :
    HostSameCore h1 { h2 with pmtu6 := h1.pmtu6, has_pmtu6 := h1.has_pmtu6 } :=
  { hs with pmtu6 := rfl, has_pmtu6 := rfl }

/-- `PathsInv` holds of the records the entries stand for, whatever they are,
while they are within their bounds. -/
theorem pathsInv_with_pmtu {c : Config} {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    (hp : PathsInv c redir st) {t : List Pmtu6} (ok : IpLayerPmtu.TableOk c.mtu.val t) :
    PathsInv c redir { st with paths := IpLayerPmtu.pmtuPaths t } :=
  ⟨hp.1, IpLayerPmtu.shape_of_table ok, hp.2.2.1, hp.2.2.2⟩

structure Pmtu6Snapshot (P : Type) where
  arena : P
  learned : Bool
  val : List Pmtu6

/-- `IpInv0` holds after the IPv6 Path MTU entries become `t` and the PMTU
records become those `t` stands for. -/
theorem ipInv0_with_pmtu
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv0 mem c e4 e6 g4 g6 s q) (t : Pmtu6Snapshot P6)
    (cache : Pmtu6Related mem { s.host with pmtu6 := t.arena, has_pmtu6 := t.learned }
      q.pmtu6Slots c.mtu.val (IpLayerPmtu.pmtuPaths t.val)) :
    IpInv0 mem c e4 e6 g4 g6 { s with host := { s.host with pmtu6 := t.arena, has_pmtu6 := t.learned } }
      { q with paths := { q.paths with paths := IpLayerPmtu.pmtuPaths t.val } } := by
  have cacheRead := cache
  obtain ⟨_, _, _, table, bounds⟩ := cacheRead
  have shape := table.symm ▸ IpLayerPmtu.shape_of_table bounds
  obtain ⟨routes, _, bounded⟩ := hinv.paths
  exact IpInvFrame.inv0_frame hinv [.pmtu6, .hasPmtu6] [.paths]
    (by ip_frame_same)
    (by ip_frame_same)
    (by
      ip_frame_rest
      case paths => exact ⟨routes, shape, bounded⟩
      case pmtu => exact cache)

/-- `IpInv` holds after the IPv6 Path MTU entries become `t` and the PMTU
records become those `t` stands for. -/
theorem ipInv_with_pmtu
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (t : Pmtu6Snapshot P6)
    (cache : Pmtu6Related mem { s.host with pmtu6 := t.arena, has_pmtu6 := t.learned }
      q.pmtu6Slots c.mtu.val (IpLayerPmtu.pmtuPaths t.val)) :
    IpInv mem c e4 e6 g4 g6 { s with host := { s.host with pmtu6 := t.arena, has_pmtu6 := t.learned } }
      { q with paths := { q.paths with paths := IpLayerPmtu.pmtuPaths t.val } } :=
  { ipInv0_with_pmtu hinv.toIpInv0 t cache with holdNone := hinv.holdNone }

/-- What `v6.too_big` does with a Packet Too Big: the Path MTU entries become `t`. -/
structure TooBigPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (mtu : U32)
    (d : Slice U8) (at_ end_ : Usize) (q0 : Bytes) (t : Pmtu6Snapshot P6) : Prop where
  too_big_ok : v6.too_big mem s.host now mtu d at_ end_ = ok { s.host with pmtu6 := t.arena, has_pmtu6 := t.learned }
  cache : Pmtu6Related mem { s.host with pmtu6 := t.arena, has_pmtu6 := t.learned }
    q.pmtu6Slots c.mtu.val (IpLayerPmtu.pmtuPaths t.val)
  /-- A report below 1280 octets, or a quote with no upper layer, changes nothing. -/
  unchanged : ((mtu.val < 1280 ∨ invokingProtocol q0 = none) →
    t.arena = s.host.pmtu6 ∧ t.learned = s.host.has_pmtu6 ∧ IpLayerPmtu.pmtuPaths t.val = q.paths.paths)
  /-- Otherwise the PMTU records change as `TooBigReceived6` allows. -/
  received : (1280 ≤ mtu.val → ∀ pr, invokingProtocol q0 = some pr → ∀ sent,
        cachedTooBig6 q.pmtu6Slots (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths now.val (Whole.key6 q0) mtu.val sent
          { q.paths with paths := IpLayerPmtu.pmtuPaths t.val })

/-- `v6.too_big` for a Packet Too Big reporting `mtu` whose message lies in `d`
from `at_` to `end_`, quoting `q0` (the octets from `at_ + 8`): the Path MTU
entries become `t`, within their bounds; nothing changes for a report below
1280 octets (RFC 8201 4: "it must discard it") or a quote with no upper layer;
otherwise the PMTU records change as `TooBigReceived6` allows for `q0`'s path
(RFC 8201 4, 5.2). -/
theorem too_big_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (hinv : IpInv0 mem c e4 e6 g4 g6 s q)
    (now : U64) (mtu : U32)
    (d : Slice U8) (at_ end_ : Usize) (hat : at_.val ≤ end_.val) (hend : end_.val ≤ d.length)
    (q0 : Bytes) (hq0 : at_.val + 8 ≤ end_.val → wire (d.val.slice (at_.val + 8) end_.val) = q0)
    (hq0len : q0.length = end_.val - at_.val - 8) :
    ∃ t : Pmtu6Snapshot P6,
      TooBigPost mem c e4 e6 g4 g6 s q now mtu d at_ end_ q0 t := by
  obtain ⟨hlo, hhi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  obtain ⟨entries, view, countEq, pathsEq, tableOk⟩ := hinv.pmtu
  let count := q.pmtu6Slots
  let current := entries.val.take count
  let existing : Pmtu6Snapshot P6 := ⟨s.host.pmtu6, s.host.has_pmtu6, current⟩
  have noChange : ∀ (run : v6.too_big mem s.host now mtu d at_ end_ = ok s.host),
      (1280 ≤ mtu.val → ∀ pr, invokingProtocol q0 = some pr → ∀ sent,
        cachedTooBig6 q.pmtu6Slots (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths now.val (Whole.key6 q0)
          mtu.val sent q.paths) → TooBigPost mem c e4 e6 g4 g6 s q now mtu d at_ end_ q0 existing := by
    intro run receive
    refine ⟨run, ⟨entries, view, countEq, rfl, tableOk⟩, fun _ => ⟨rfl, rfl, pathsEq.symm⟩, ?_⟩
    intro positive pr quote sent
    have same : ({ q.paths with paths := IpLayerPmtu.pmtuPaths current } : HostPaths) = q.paths := by
      rw [← pathsEq]
    rw [same]
    exact receive positive pr quote sent
  have hkeep : v6.too_big mem s.host now mtu d at_ end_ = ok s.host →
      (mtu.val < 1280 ∨ invokingProtocol q0 = none) →
      ∃ t : Pmtu6Snapshot P6, TooBigPost mem c e4 e6 g4 g6 s q now mtu d at_ end_ q0 t := by
    intro run why
    refine ⟨existing, noChange run ?_⟩
    intro positive pr quote _
    rcases why with below | none
    · omega
    · rw [none] at quote
      cases quote
  have hmtu_u : (UScalar.cast .Usize mtu : Usize).val = mtu.val := U32.cast_Usize_val_eq mtu
  have h1280_v : v6.MTU_MIN.val = 1280 := by unfold v6.MTU_MIN; rfl
  by_cases hlt1280 : UScalar.cast .Usize mtu < v6.MTU_MIN
  · have hlt_v : mtu.val < 1280 := by
      have h1 : (UScalar.cast .Usize mtu : Usize).val < v6.MTU_MIN.val := by scalar_tac
      omega
    exact hkeep (by
      unfold v6.too_big
      exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by rw [v6_if_t hlt1280])) (Or.inl hlt_v)
  have hge_v : 1280 ≤ mtu.val := by
    have h1 : v6.MTU_MIN.val ≤ (UScalar.cast .Usize mtu : Usize).val := by scalar_tac
    omega
  obtain ⟨diff, hdiff_ok, hdiff_v⟩ := ok_of_spec (UScalar.sub_spec (x := end_) (y := at_) hat)
  have hdiff_val : diff.val = end_.val - at_.val := hdiff_v.1
  by_cases hshort : diff < 8#usize
  · have hq0_nil : q0.length < 40 := by
      have : diff.val < 8 := hshort
      omega
    have hnone : invokingProtocol q0 = none := by
      unfold invokingProtocol; rw [v6_if_t (Or.inl hq0_nil)]
    exact hkeep (by
      unfold v6.too_big
      exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by
        rw [v6_if_f hlt1280]; exact v6_step_bind hdiff_ok (by rw [v6_if_t hshort])))
      (Or.inr hnone)
  have hle8 : at_.val + 8 ≤ end_.val := by
    have : ¬ diff.val < 8 := hshort
    omega
  have hadd8 : at_.val + 8 ≤ Usize.max := Nat.le_trans hle8 (by scalar_tac)
  obtain ⟨at8, hat8, hat8v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 8#usize) hadd8)
  have hat8_val : at8.val = at_.val + 8 := hat8v
  obtain ⟨qsl, hqsl_ok, hqsl_v, _⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := at8, «end» := end_ } d
      (by change at8.val ≤ end_.val; omega) hend)
  dsimp only at hqsl_v
  have hqsl_w : wire qsl.val = q0 := by rw [hqsl_v, hat8_val]; exact hq0 hle8
  have hqsl_w' : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) qsl.val = q0 := hqsl_w
  obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C qsl)
  rw [hqsl_w'] at hfix_spec
  cases ofix with
  | none =>
    have hbad : q0.length < 40 ∨ v6Version q0 ≠ 6 := by
      rcases hfix_spec with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2.2
    have hnone : invokingProtocol q0 = none := by
      unfold invokingProtocol; rw [v6_if_t hbad]
    exact hkeep (by
      unfold v6.too_big
      exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by
        rw [v6_if_f hlt1280]; exact v6_step_bind hdiff_ok (by
          rw [v6_if_f hshort]; exact v6_step_bind hat8 (v6_step_bind hqsl_ok (v6_step_bind hfix_ok rfl))))) (Or.inr hnone)
  | some orig =>
    have hfx := Ipv6FixedFields.of (f := orig) hfix_spec
    have hq40 := hfx.len_ge_40; have hqv6 := hfx.version_6; have hqnh := hfx.next_header_eq
    have hqdst := hfx.destination_eq
    have h40_hdr : v6.HEADER = 40#usize := by unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl
    have hqlen_eq : qsl.length = q0.length := by rw [← hqsl_w, wire_length]
    obtain ⟨ou, hou_ok, hou_eq⟩ :=
      ok_of_spec (Ipv6Upper.ipv6_upper qsl orig.next_header v6.HEADER (qsl.length + 1) (by omega))
    have hqu_eq : quotedUpper (qsl.length + 1) (List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) qsl.val)
        orig.next_header.val v6.HEADER.val = chainUpperAt (v6NextHeader q0) 40 (q0.drop 40) := by
      rw [hqsl_w', h40_hdr, show (40#usize : Usize).val = 40 from rfl, hqnh]
      exact quotedUpper_eq_chainUpperAt q0 (qsl.length + 1) (v6NextHeader q0) 40 (by omega) hq40
    rw [hqu_eq] at hou_eq
    have hshift : chainUpperAt (v6NextHeader q0) 40 (q0.drop 40) =
        (chainUpperAt (v6NextHeader q0) 0 (q0.drop 40)).map (fun p => (p.1, p.2 + 40)) := by
      simpa using chainUpperAt_shift (v6NextHeader q0) 0 40 (q0.drop 40)
    cases ou with
    | none =>
      have hcu0 : chainUpperAt (v6NextHeader q0) 0 (q0.drop 40) = none := by
        rw [hshift] at hou_eq
        cases h0 : chainUpperAt (v6NextHeader q0) 0 (q0.drop 40) with
        | none => rfl
        | some _ => rw [h0] at hou_eq; simp at hou_eq
      have hnone : invokingProtocol q0 = none := by
        unfold invokingProtocol
        rw [v6_if_f (by push Not; exact ⟨hq40, hqv6⟩), chainUpper_of_chainUpperAt (q0.drop 40) (v6NextHeader q0) 0,
          hcu0]
        rfl
      exact hkeep (by
        unfold v6.too_big
        exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by
          rw [v6_if_f hlt1280]; exact v6_step_bind hdiff_ok (by
            rw [v6_if_f hshort]; exact v6_step_bind hat8 (v6_step_bind hqsl_ok (v6_step_bind hfix_ok (v6_step_bind hou_ok rfl)))))) (Or.inr hnone)
    | some pr_up =>
      have finish {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
          (run : Host.too_big6 mem s.host now orig.destination mtu = ok host) :
          v6.too_big mem s.host now mtu d at_ end_ = ok host := by
        unfold v6.too_big
        exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by
          rw [v6_if_f hlt1280]; exact v6_step_bind hdiff_ok (by
            rw [v6_if_f hshort]; exact v6_step_bind hat8 (v6_step_bind hqsl_ok (v6_step_bind hfix_ok (v6_step_bind hou_ok run)))))
      by_cases disabled : q.pmtu6Slots = 0
      · refine ⟨existing, noChange (finish (IpLayerPmtu.too_big6_disabled mem s.host now orig.destination mtu
            (countEq.symm.trans disabled))) ?_⟩
        intro _ _ _ _
        simp [cachedTooBig6, disabled]
      have active : 0 < s.host.path_mtu_entries.2.val := countEq ▸ Nat.pos_of_ne_zero disabled
      obtain ⟨storage, updated, a, observed⟩ :=
        IpLayerPmtu.too_big6_spec mem hinv.memLaws s.host now orig.destination mtu
          (by rw [hinv.cfgEq]; omega) active entries view
      have size : current.length = count := by
        apply List.length_take_of_le
        change q.pmtu6Slots ≤ entries.length
        rw [countEq]
        exact view.fits
      have width : count ≤ 256 ^ 16 := by
        change q.pmtu6Slots ≤ _
        rw [countEq]
        have hv := s.host.path_mtu_entries.2.hBounds
        cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
      have hslot : IpLayerPmtu.slotOf count (Whole.key6 q0).destination = orig.destination.val % count := by
        show IpLayerPmtu.slotOf count (destination6 q0) = _
        rw [destination6_eq q0 hq40, ← hqdst]
        exact IpLayerPmtu.slotOf_natBytes _ _ (by have := orig.destination.hmax; simpa using this)
      let cfg := q.cfg6 (hostOf c e4 e6 g4 g6)
      have native := hinv.pmax.mtu6_eq
      have floor := hinv.pmax.mtu6_floor
      have bounded := hinv.pmax.mtu6_le
      have positive : 0 < cfg.mtu6 := by
        change min c.mtu.val 1280 ≤ cfg.mtu6 at floor
        omega
      have estimate := observed.estimate
      dsimp only at estimate
      have hrec := fun sent => IpLayerPmtu.too_big6_received_effective cfg
        (cfg6_pmtuPath6 c e4 e6 g4 g6 q) rfl
        floor bounded positive size (Nat.pos_of_ne_zero disabled) width pathsEq tableOk
        (k := Whole.key6 q0) rfl now mtu hge_v a (by
          have hslot' : IpLayerPmtu.slotOf q.pmtu6Slots (Whole.key6 q0).destination =
              orig.destination.val % q.pmtu6Slots := hslot
          rw [hslot']
          simpa only [count, current, countEq, cfg, native] using estimate) sent
      let t : Pmtu6Snapshot P6 := ⟨storage, true, updated.val.take count⟩
      have table : t.val = current.set (IpLayerPmtu.slotOf count (Whole.key6 q0).destination) ⟨a, now⟩ := by
        rw [hslot]
        simp only [t, current, count, countEq, observed.table_eq]
      refine ⟨t,
        { too_big_ok := finish observed.run
          cache := ⟨updated, observed.view, countEq, rfl, by change IpLayerPmtu.TableOk _ t.val; rw [table]; exact (hrec true).2⟩
          unchanged := ?_
          received := fun _ _ _ sent => by rw [cachedTooBig6, ite_eq_right disabled, table]; exact (hrec sent).1 }⟩
      rintro (hlt | hnone)
      · omega
      · exfalso
        rcases pr_up with ⟨pr_u, up_u⟩
        have hcu40 : chainUpperAt (v6NextHeader q0) 40 (q0.drop 40) = some (pr_u.val, up_u.val) := hou_eq.symm
        rw [hshift] at hcu40
        unfold invokingProtocol at hnone
        rw [v6_if_f (by push Not; exact ⟨hq40, hqv6⟩), chainUpper_of_chainUpperAt (q0.drop 40) (v6NextHeader q0) 0]
          at hnone
        cases h0 : chainUpperAt (v6NextHeader q0) 0 (q0.drop 40) with
        | none => rw [h0] at hcu40; simp at hcu40
        | some _ => rw [h0] at hnone; simp at hnone

end IpLayerV6
