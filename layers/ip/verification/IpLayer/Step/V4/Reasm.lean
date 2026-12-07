import IpLayer.Lemmas.V4.Reasm.Ipv4ReassembledHeaderEq
import IpLayer.Lemmas.V4.Refused
import IpLayer.Lemmas.SpecFields.HostRules
import IpLayer.Lemmas.SpecFields.Pmtu4
import IpLayer.Lemmas.SpecFields.ProtoFrag
import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Lemmas.SpecFields.StepReasm6
import IpLayer.Lemmas.SpecFields.StepReasm

/-! # IP layer proofs: V4 Reasm

This file: `step_bind`, `released_cache`, `released_step`, `completed_step`, `reasm4_delivers_internal`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

private theorem step_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-- What `v4.released` does with the held datagram of `hd`: its path MTU cache `slots` after the
release observes the datagram when it is ICMP and is unchanged otherwise. -/
structure ReleasedCache4
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hd : V4HeldData mem c e4 e6 g4 g6 s q) (slots : P4) (flag : Bool) (entries : Slice PathMtu4) : Prop where
  run : v4.released mem s.host hd.cast hd.unit = ok { s.host with pmtu4 := slots, has_pmtu4 := flag }
  view : IpLayerPmtu.Pmtu4View mem { s.host with pmtu4 := slots, has_pmtu4 := flag } entries
  cache : IpLayerPmtu.ipv4CacheOf entries s.host.path_mtu_entries.1.val =
        (if v4Protocol (wire hd.unit.val) = 1 then
          q.pmtu4.observeIcmp (hostOf c e4 e6 g4 g6) (wire hd.unit.val) (castOf hd.cast)
         else q.pmtu4)
  /-- Every set path MTU is at least the IPv4 minimum of 68 octets. -/
  floor : ∀ row ∈ entries.val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val
  unchanged : v4Protocol (wire hd.unit.val) ≠ 1 → slots = s.host.pmtu4 ∧ flag = s.host.has_pmtu4

/-- The held IPv4 release changes only the observed cache, and only for ICMP. -/
theorem V4HeldData.released_cache
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hd : V4HeldData mem c e4 e6 g4 g6 s q) :
    ∃ slots flag entries, ReleasedCache4 hd slots flag entries := by
  let cfg := hostOf c e4 e6 g4 g6
  let packet := wire hd.unit.val
  let link := hd.cast
  obtain ⟨accepted, valid⟩ : Accepted4 cfg packet (castOf link) ∧
      (v4Protocol packet = 1 → IcmpAccepted4 cfg packet (castOf link)) := by
    rcases hd.outcome with ⟨notIcmp, out, received, pr, d, rfl, _⟩ | ⟨isIcmp, h, _⟩
    · exact ⟨received.1, fun hp => False.elim (notIcmp hp)⟩
    · exact ⟨h.1, fun _ => h⟩
  obtain ⟨entries, pmtuView, preCache, pmtuFloor⟩ := hd.hostInv.pmtu4
  obtain ⟨ot, taken, spec⟩ := ok_of_spec (taken_spec hd.unit)
  cases ot with
  | none => exact False.elim (spec ⟨accepted.1, accepted.2.2.2⟩)
  | some h =>
    obtain ⟨wf, _, _, _, head, total, _, _, _, _, _, _, protocol, src, dst⟩ := spec
    have hicmp : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
    by_cases hp : v4Protocol packet = 1
    · have hp' : h.protocol = v4.ICMP := by
        apply UScalar.eq_of_val_eq
        rw [protocol, hicmp]
        exact hp
      obtain ⟨as4, as4Read, as4Len, as4Eq⟩ := hd.hostInv.addr4
      obtain ⟨ac, addressed, castEq⟩ := ok_of_spec
        (addressed4_spec mem c e4 e6 g4 g6 hd.hostInv.cfgOk s.host as4 as4Read as4Len as4Eq
          hd.hostInv.groups4Len hd.hostInv.groups4Take
          (by rw [hd.hostInv.cfgEq]; exact hd.hostInv.anyIpOff) (by rw [hd.hostInv.cfgEq]) h.source h.destination hd.cast)
      have matched := addressed4_iff_spec c e4 e6 g4 g6 hd.hostInv.cfgOk packet wf.1
        h.source h.destination src dst link
      rw [← castEq] at matched
      have ours := matched.2.1
      have dest := destination_bytes packet h.destination wf.1 dst
      have localEq : cfg.local4 (destination4 packet) = true ↔ IsLocal4 e4 h.destination := by
        rw [dest]
        exact local4_hostOf_iff c e4 e6 g4 g6 h.destination
      have linkEq : castOf link ≠ .broadcast ↔ link ≠ .Broadcast := by
        cases link <;> simp [castOf]
      by_cases hOurs : ac = .Ours
      · have headTotal : h.header_len.val ≤ h.total_len.val := by rw [head, total]; exact wf.fields.header_le_total
        have totalLength : h.total_len.val ≤ hd.unit.length := by
          have bound := wf.fields.total_le_len
          rw [wire_length] at bound; rw [total]; exact bound
        obtain ⟨msg, msgRun, msgEq, msgLen⟩ := ok_of_spec (show
            core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) hd.unit
              { start := h.header_len, «end» := h.total_len } ⦃ m =>
              m.val = hd.unit.val.slice h.header_len.val h.total_len.val ∧
              m.length = h.total_len.val - h.header_len.val ⦄ by
          step as ⟨m, eq, len⟩; exact ⟨eq, len⟩)
        have wireMsg : wire msg.val = payload4 packet := by
          change wire msg.val = payload4 (wire hd.unit.val)
          rw [msgEq, head, total]; unfold payload4 slice v4HeaderLen
          simp only [List.slice, wire_take, wire_drop]
        obtain ⟨checksum, long, _⟩ := (valid hp).2.2 none
        unfold control4 at checksum long
        have checked : ChecksumVerifies (payload4 packet) := checksum
        have checkedSum : Wire.onesSum (FictionetSpec.Ip.toWire (payload4 packet)) = 65535 := checked
        have longMsg : 8 ≤ msg.length := by rw [← wireMsg, wire_length] at long; exact long
        have minMsg : Slice.len msg ≥ 8#usize := longMsg
        obtain ⟨csum, readCsum, csumIff⟩ := ok_of_spec (IpCodecWire.checksum_verifies msg)
        have csumZero : csum = 0#u16 := by
          apply UScalar.eq_of_val_eq
          exact csumIff.mpr (by change ChecksumVerifies (wire msg.val); rw [wireMsg]; exact checked)
        obtain ⟨kind, readKind, kindEq⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
        obtain ⟨code, readCode, codeEq⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
        have kindV : icmpType (payload4 packet) = kind.val := by
          unfold icmpType; rw [← wireMsg, kindEq]; unfold byteAt wire
          simp [List.getElem?_eq_getElem (show 0 < msg.val.length by simpa [Slice.length] using (show 0 < msg.length by omega))]
        have codeV : icmpCode (payload4 packet) = code.val := by
          unfold icmpCode; rw [← wireMsg, codeEq]; unfold byteAt wire
          simp [List.getElem?_eq_getElem (show 1 < msg.val.length by simpa [Slice.length] using (show 1 < msg.length by omega))]
        have localHost := localEq.mpr (ours.mp hOurs).2.1
        have localLink := linkEq.mpr (ours.mp hOurs).2.2
        have mtuFloor : 68 ≤ cfg.mtu4 := by
          change 68 ≤ c.mtu.val
          have bound := hd.hostInv.cfgOk.mtu_ge
          split at bound <;> omega
        by_cases enable : kind = 3#u8 ∧ code = 4#u8
        · obtain ⟨slots, flag, updated, run, view, read, floor⟩ :=
            fragmentation_needed_observed mem hd.hostInv.memLaws s.host h.destination msg longMsg cfg.mtu4 mtuFloor
              hd.hostInv.cfgOk.mtu_le hd.hostInv.pmax.payload4 entries pmtuView pmtuFloor
          refine ⟨slots, flag, updated, {
            run := ?_,
            view := view,
            cache := ?_,
            floor := floor,
            unchanged := fun no => False.elim (no hp) }⟩
          · unfold v4.released
            simp only [taken, bind_ok, hp', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              addressed, hOurs, msgRun, minMsg, readCsum, csumZero, readKind, enable.1,
              readCode, enable.2, run]
          · rw [ite_eq_left hp, read, wireMsg, ← preCache, ← dest]
            have typeThree : icmpType (payload4 packet) = 3 := kindV.trans (congrArg UScalar.val enable.1)
            have codeFour : icmpCode (payload4 packet) = 4 := codeV.trans (congrArg UScalar.val enable.2)
            change _ = q.pmtu4.observeIcmp cfg packet (castOf link)
            simp [Pmtu4Cache.observeIcmp, localHost, localLink, checkedSum, typeThree, codeFour]
        · refine ⟨s.host.pmtu4, s.host.has_pmtu4, entries, {
          view := pmtuView,
            run := ?_,
            cache := ?_,
            floor := pmtuFloor,
            unchanged := fun _ => ⟨rfl, rfl⟩ }⟩
          · unfold v4.released
            by_cases k : kind = 3#u8
            · have nc : code ≠ 4#u8 := fun hc => enable ⟨k, hc⟩
              simp only [taken, bind_ok, hp', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                addressed, hOurs, msgRun, minMsg, readCsum, csumZero, readKind, k, readCode, nc]
            · simp only [taken, bind_ok, hp', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                addressed, hOurs, msgRun, minMsg, readCsum, csumZero, readKind, k]
          · rw [ite_eq_left hp]
            change _ = q.pmtu4.observeIcmp cfg packet (castOf link)
            unfold Pmtu4Cache.observeIcmp
            dsimp only
            split
            · rename_i qualifies
              have learns := Pmtu4Learns.of_cond qualifies
              exact False.elim (enable ⟨UScalar.eq_of_val_eq (kindV.symm.trans learns.icmp_type),
                UScalar.eq_of_val_eq (codeV.symm.trans learns.icmp_code)⟩)
            · exact preCache.symm
      · refine ⟨s.host.pmtu4, s.host.has_pmtu4, entries, {
          view := pmtuView,
          run := ?_,
          cache := ?_,
          floor := pmtuFloor,
          unchanged := fun _ => ⟨rfl, rfl⟩ }⟩
        · unfold v4.released
          simp only [taken, bind_ok, hp', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            addressed]
          cases ac <;> first | exact (hOurs rfl).elim | simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        · rw [ite_eq_left hp]
          change _ = q.pmtu4.observeIcmp cfg packet (castOf link)
          unfold Pmtu4Cache.observeIcmp
          dsimp only
          split
          · rename_i qualifies
            exact False.elim (hOurs (ours.mpr ⟨accepted.2.2.1, localEq.mp qualifies.1, linkEq.mp qualifies.2.1⟩))
          · exact preCache.symm
    · have hp' : h.protocol ≠ v4.ICMP := by
        intro e; apply hp; rw [← protocol, e, hicmp]; rfl
      refine ⟨s.host.pmtu4, s.host.has_pmtu4, entries, {
        view := pmtuView,
        run := ?_,
        cache := by rw [ite_eq_right hp]; exact preCache.symm,
        floor := pmtuFloor,
        unchanged := fun _ => ⟨rfl, rfl⟩ }⟩
      unfold v4.released
      have notIcmp : (h.protocol != v4.ICMP) = true := bne_iff_ne.mpr hp'
      simp only [taken, bind_ok, notIcmp, ↓reduceIte]

/-- Letting the held datagram go observes its notice at release. -/
theorem V4HeldData.released_step
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hd : V4HeldData mem c e4 e6 g4 g6 s q) (now : Nat) :
    Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
      (.releaseHeld now hd.k (some (wire hd.unit.val, castOf hd.cast))) hd.releasedState := by
  obtain ⟨_, _, _, _, hk⟩ := hd.kV4
  refine StepReleaseHeldFacts.step
    { held_eq := hd.heldEq, r := hd.r, n := hd.n, z := hd.z, paths := q.paths,
      cache4 := hd.releasedState.pmtu4, mem := hd.memQ, finished := hd.finished, released := ?_,
      cache := ?_, state_eq := rfl }
  · rw [hk]; rfl
  · rw [hk, HeldReleasedCache4]
    refine ⟨Rebuilt4.rebuilt (body := hd.body) (code := hd.code)
      { reassembles := hd.reasmBody, ecn := hd.reasmEcn, full_eq := hd.fullEq }, hd.linkEq, ?_, ?_⟩
    · intro eligible
      simp [releasedState, eligible.2]
    · intro ineligible
      rcases hd.outcome with ⟨notIcmp, _⟩ | ⟨icmp, accepted, _⟩
      · simp [releasedState, notIcmp]
      · exact False.elim (ineligible ⟨accepted.1, icmp⟩)

/-- The step `ev` of the whole host that passing up the held datagram of `hd` refines, handing up
`u` at `now`; `r` is the whole host. -/
structure CompletedStep4
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hd : V4HeldData mem c e4 e6 g4 g6 s q) (now : Nat)
    (r : Machines.Rfc Whole.Ev Whole.Below Whole.Up Whole.FromTransport Whole.Down)
    (ev : Whole.Ev) (u : Whole.Up) : Prop where
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev hd.releasedState
  below : r.below ev = []
  above : r.above ev = []
  up : r.up ev = [u]
  down : r.down ev = []
  time : r.time ev = none ∨ r.time ev = some now
  read : ReadUp4 hd.u u

/-- Passing up the held record observes the same notice at completion. -/
theorem V4HeldData.completed_step
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hd : V4HeldData mem c e4 e6 g4 g6 s q) (now : Nat) :
    let r := Whole.whole (hostOf c e4 e6 g4 g6) ipChoices
    ∃ ev u, CompletedStep4 hd now r ev u := by
  rcases hd.outcome with ⟨notIcmp, out, received, pr, d, rfl, up⟩ |
    ⟨icmp, accepted, out, received, ⟨pr, e, rfl, up⟩, answer⟩
  · refine ⟨.completeReasm4 hd.k (wire hd.unit.val) (castOf hd.cast) (.transport pr d), .upward (.transport pr d), {
      step := ?_,
      below := rfl,
      above := rfl,
      up := rfl,
      down := rfl,
      time := Or.inl rfl,
      read := up }⟩
    exact StepCompleteReasm4Facts.step
        { r := hd.r, n := hd.n, z := hd.z, body := hd.body, code := hd.code, mem := hd.memQ,
          key_v4 := hd.kV4, finished := hd.finished, fits := hd.fitLimit, reassembles := hd.reasmBody,
          ecn := hd.reasmEcn, full_eq := hd.fullEq, link_group := hd.linkEq, recv := received,
          not_accepted_icmp := (fun h => notIcmp h.1),
          state_eq := (by simp [releasedState, hd.heldEq, notIcmp]) }
  · obtain ⟨act, response⟩ := answer now q.paths
    refine ⟨.completeReasmIcmp4 now hd.k (wire hd.unit.val) (castOf hd.cast) (.error pr e) act [], .upward (.error pr e), {
      step := ?_,
      below := rfl,
      above := rfl,
      up := rfl,
      down := rfl,
      time := Or.inr rfl,
      read := up }⟩
    exact StepCompleteReasmIcmp4Facts.step
        { r := hd.r, n := hd.n, z := hd.z, body := hd.body, code := hd.code, mem := hd.memQ,
          key_v4 := hd.kV4, finished := hd.finished, fits := hd.fitLimit, reassembles := hd.reasmBody,
          ecn := hd.reasmEcn, full_eq := hd.fullEq, link_group := hd.linkEq, icmp_protocol := icmp,
          accepted := accepted.1, recv_icmp := received, paths := q.paths, owed' := q.owed,
          answer := response, rerouted := rerouted_refl _ _ _,
          state_eq := (by simp [releasedState, hd.heldEq, icmp]) }

/-- Internal RFC 791 / RFC 3168 IPv4 reassembly delivery theorem (wrapped by
`IpLayerTop.reasm4_delivers_rfc` with zero `layers/ip/verification` terms in the statement). -/
theorem reasm4_delivers_internal
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (atIdx : Usize)
    (s4 : Slice Cidr4) (ss : Slice reasm.Slot) (bs : Slice U8)
    (fs : List Ipv4Datagram) (first last : Ipv4Datagram) (hdr : Bytes)
    (hcfg : s.host.config = c) (hok : ConfigOk c e4 e6 g4 g6)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref s.host.v4 = ok s4)
    (hs4le : s.host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take s.host.v4_len.val = e4)
    (hg4le : s.host.groups4_len.val ≤ 8) (hg4eq : s.host.groups4.val.take s.host.groups4_len.val = g4)
    (hSl : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_SlotsSliceSlotInst
      mem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      mem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hdm_le : s.reasm.data_max.val ≤ 65472)
    (hdm_mod : s.reasm.data_max.val % 8 = 0)
    (hhold_none : s.reasm.holding = s.reasm.count)
    (hat : atIdx.val < s.reasm.count.val)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hcnt_le : s.reasm.count.val ≤ ss.length)
    (hblen : s.reasm.count.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) ≤ bs.length)
    (hvl : atIdx.val < ss.val.length)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN)
    (htot_le : (ss.val[atIdx.val]'hvl).total.val ≤ s.reasm.data_max.val)
    (h20 : 20 ≤ (ss.val[atIdx.val]'hvl).head.val)
    (h60 : (ss.val[atIdx.val]'hvl).head.val ≤ 60)
    (hfit_mtu : (ss.val[atIdx.val]'hvl).head.val + (ss.val[atIdx.val]'hvl).total.val ≤ c.mtu.val)
    (hhdr_eq : wire (slotHeadBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).head.val) = hdr)
    (hihl : v4Ihl hdr * 4 = hdr.length)
    (hecn_fold : (ss.val[atIdx.val]'hvl).ecn.val =
      (fs.map (fun f => f.header.tos.toNat % 4)).foldl (fun acc x => acc ||| 2 ^ x) 0)
    (hecn_nomix : ¬ (0 ∈ fs.map (fun f => f.header.tos.toNat % 4) ∧
      3 ∈ fs.map (fun f => f.header.tos.toNat % 4)))
    (hfs_valid : ∀ f ∈ fs, ¬ Ipv4Whole f ∧ ∃ b, ¬ Ipv4MustReject b ∧ ipv4Meaning b = some f)
    (hfs_same : ∀ a ∈ fs, ∀ b ∈ fs, SameIpv4Datagram a b)
    (hfirst_in : first ∈ fs) (hfirst0 : fragStart first = 0)
    (hfirst_m : ipv4Meaning (hdr ++ first.payload) = some first)
    (hlast_in : last ∈ fs) (hlast_mf : last.header.mf = false)
    (hlast_end : fragEnd last = (ss.val[atIdx.val]'hvl).total.val)
    (hbody_cov : ∀ k < (ss.val[atIdx.val]'hvl).total.val, ∃ f ∈ fs,
      fragStart f ≤ k ∧ k < fragEnd f ∧
      (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val))[k]? =
        f.payload[k - fragStart f]?)
    (hdeliver : ∀ code < 4,
      let full := reassembledEcn4 hdr (ss.val[atIdx.val]'hvl).total.val code ++
        wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val)
      Accepted4 (hostOf c e4 e6 g4 g6) full (castOf (ss.val[atIdx.val]'hvl).cast) ∧
      v4Protocol full ≠ 1 ∧
      (hostOf c e4 e6 g4 g6).upper4 (v4Protocol full) = true) :
    ∃ s' pr dg d,
      v4.reassembled mem s now atIdx = ok (.Held, s') ∧
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held mem s' =
        ok (some (.Upward (.Transport pr dg))) ∧
      ipv4Meaning (wire dg.packet.val) = some d ∧
      Ipv4Reassembly fs d := by
  let sl := ss.val[atIdx.val]'hvl
  have h20_sl : 20 ≤ sl.head.val := h20
  have h60_sl : sl.head.val ≤ 60 := h60
  have hmtu_sl : sl.head.val + sl.total.val ≤ c.mtu.val := hfit_mtu
  have htot_le_sl : sl.total.val ≤ s.reasm.data_max.val := htot_le
  obtain ⟨unit, backU, hum⟩ :=
    reasm_unit_mut_local mem s.reasm atIdx ss bs hRe hdm_le hdm_mod hat hss hbs hblen hvl
      (by omega) htot_ne htot_le
  have hslot := hum.slot; have humut := hum.unit_mut; have hu_val := hum.unit_val
  have hu_len := hum.unit_length; have hbackU := hum.write_back
  dsimp only at hslot hu_val hu_len
  have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; omega
  have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length := by
    unfold slotBytesNat; rw [hceil]; exact Nat.le_trans (Nat.mul_le_mul_right _ hat) hblen
  have hlen_bs : slotBase s.reasm.data_max.val atIdx.val + 128 + sl.total.val ≤ bs.val.length := by
    unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
    simpa [Slice.length] using (show _ ≤ bs.length by omega)
  let body := wire (slotDataBytes bs s.reasm.data_max.val atIdx.val sl.total.val)
  have hunit_app : wire unit.val = hdr ++ body := by
    rw [hu_val, slotUnitBytes_eq_append bs s.reasm.data_max.val atIdx.val sl.head.val sl.total.val (by omega) hlen_bs,
      wire_append, hhdr_eq]
  have hhdr_len : hdr.length = sl.head.val := by
    have h1 : wire (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val) = hdr := hhdr_eq
    have := congrArg List.length h1; rw [wire_length] at this
    unfold slotHeadBytes at this; rw [List.slice_length] at this
    unfold slotBase slotBytesNat at hsb this; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil] at this
    simp only [Slice.length] at hsb; omega
  have hbody_len : body.length = sl.total.val := by
    unfold body slotDataBytes; rw [wire_length, List.slice_length]; omega
  have hng_mtu : ¬ (Slice.len unit > s.host.config.mtu) := by
    intro hgt; have : s.host.config.mtu.val < unit.length := hgt
    rw [hcfg] at this; omega
  obtain ⟨b1, hb1, hb1v⟩ := slice_idx_ok unit 1#usize 1 rfl (by omega)
  have hba1_eq : byteAt hdr 1 = b1.val := by
    have h1 : byteAt (wire unit.val) 1 = b1.val := by
      rw [hb1v]; unfold byteAt wire
      simp [List.getElem?_eq_getElem (show 1 < unit.val.length by show 1 < unit.length; omega)]
    rw [← h1, hunit_app]; unfold byteAt; rw [List.getElem?_append_left (by omega)]
  have hfirst_tos : first.header.tos.toNat = byteAt hdr 1 := by
    have hm := hfirst_m; unfold ipv4Meaning at hm; dsimp only at hm
    split at hm; swap; · cases hm
    cases hopt : interpretAll _ false true with
    | error _ => rw [hopt] at hm; cases hm
    | ok _ =>
      rw [hopt] at hm; simp only [Option.some.injEq] at hm
      have hteq : first.header.tos = BitVec.ofNat 8 (v4Tos (hdr ++ first.payload)) :=
        (congrArg (fun d => d.header.tos) hm).symm
      rw [hteq]; unfold v4Tos byteAt; rw [List.getElem?_append_left (by omega), BitVec.toNat_ofNat]
      have hlt256 : (hdr[1]?.map UInt8.toNat).getD 0 < 256 := by
        cases h : hdr[1]? with
        | none => simp
        | some b => simp; exact UInt8.toNat_lt b
      exact Nat.mod_eq_of_lt hlt256
  have hfirst_in_ecn : b1.val % 4 ∈ fs.map (fun f => f.header.tos.toNat % 4) := by
    rw [← hba1_eq, ← hfirst_tos]
    exact List.mem_map.mpr ⟨first, hfirst_in, rfl⟩
  obtain ⟨ecn, hecn_op, hecn_rfc⟩ := ecn_rfc (fs.map (fun f => f.header.tos.toNat % 4))
    sl.ecn b1 hecn_fold hfirst_in_ecn hecn_nomix
  have hmax65 : unit.length ≤ 65535 := by have := hok.mtu_le; omega
  obtain ⟨unit1, hrejoin⟩ :=
    ipv4_rejoin_eq_reassembledEcn4 unit sl.head ecn hdr body hunit_app hhdr_len h20 h60
      hmax65 hecn_rfc.1
  have hrej := hrejoin.run
  have hlen1 := hrejoin.length_eq
  have hfull_eq := hrejoin.bytes
  have hwhole1 := hrejoin.whole
  have htl1 := hrejoin.total_len
  rw [hbody_len] at hfull_eq
  let r_mut := backU unit1
  have hwb_m := hbackU unit1 hlen1
  have hslots_m := hwb_m.slots_eq; have hcnt_m := hwb_m.count_eq
  have hhold_m := hwb_m.holding_eq; have hunit_m := hwb_m.unit_eq
  obtain ⟨ou, hheld_op, hheld_post⟩ :=
    v4_held_spec mem c e4 e6 g4 g6 s.host hcfg hok hok.any_ip_off s4 hs4 hs4le hs4eq
      hg4le hg4eq sl.cast unit1 hwhole1
  obtain ⟨hacc1, hpr1_ne1, hup4⟩ := hdeliver ecn.val hecn_rfc.1
  rw [← hfull_eq] at hacc1 hpr1_ne1 hup4
  cases ou with
  | none =>
    exfalso; rcases hheld_post with hna | ⟨hp1, _⟩
    · exact hna hacc1
    · exact hpr1_ne1 hp1
  | some u =>
    obtain ⟨_, _, _, htr_u, hout_u⟩ := hheld_post
    rcases hout_u with ⟨_, out, _, pr_r, d_r, rfl, hru⟩ | ⟨hp1, _⟩
    · cases u with
      | ProbeDue _ _ => exact False.elim hru
      | Upward up =>
        cases up with
        | Error _ _ => exact False.elim hru
        | Transport pr dg =>
          obtain ⟨hdg_w, _⟩ := htr_u pr dg rfl
          have hdat4_u1 : datagram4 (wire unit1.val) = wire unit1.val := by
            unfold datagram4
            have hwl : (wire unit1.val).length = unit1.length := by simp [Slice.length]
            rw [htl1, ← hwl, List.take_length]
          rw [hdat4_u1] at hdg_w
          obtain ⟨r1, ss1, hvl1', hhold⟩ :=
            reasm_hold_unit mem r_mut atIdx unit1 hSl
              (by rw [hhold_m, hcnt_m]; exact hhold_none) ss (by rw [hslots_m]; exact hss)
              (by rw [hcnt_m]; exact hcnt_le) hvl hunit_m
          have hhold_ok := hhold.run
          have hcnt1 := hhold.count
          have hholding1 := hhold.holding
          have hss1 := hhold.slots_ref
          have hk1 := hhold.key
          have hcast1 := hhold.cast
          have hunit1 := hhold.unit_kept
          have hrun : v4.reassembled mem s now atIdx = ok (.Held, { s with reasm := r1 }) := by
            unfold v4.reassembled
            refine step_bind hslot (step_bind humut ?_)
            change (if Slice.len unit > s.host.config.mtu then _ else _) = _
            simp only [hng_mtu, ↓reduceIte]
            refine step_bind hb1 (step_bind hecn_op (step_bind hrej ?_))
            change (if true = true then _ else _) = _
            simp only [↓reduceIte]
            refine step_bind hunit_m (step_bind hheld_op ?_)
            simp only [core.option.Option.is_some]
            exact step_bind hhold_ok rfl
          have hidx1_ok : Slice.index_usize ss1 atIdx = ok (ss1.val[atIdx.val]'hvl1') := by
            obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss1 atIdx (by simpa [Slice.length] using hvl1'))
            rw [hx, hxv]
          have hheld_top :
              Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
                mem { s with reasm := r1 } = ok (some (.Upward (.Transport pr dg))) := by
            unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
            have hnge : ¬ (atIdx >= r1.count) := by rw [hcnt1, hcnt_m]; scalar_tac
            have hv4_1 : (ss1.val[atIdx.val]'hvl1').key.version = .V4 := by rw [hk1]; exact hv4
            have hcast_1 : (ss1.val[atIdx.val]'hvl1').cast = sl.cast := hcast1
            simp only [hholding1, hnge, ↓reduceIte, hss1, bind_ok, hidx1_ok, hunit1, hv4_1, hcast_1, hheld_op]
          obtain ⟨ot, _, htk⟩ := ok_of_spec (taken_spec unit1)
          obtain ⟨d, hdm⟩ : ∃ d, ipv4Meaning (wire unit1.val) = some d := by
            cases ot with
            | none => exact absurd ⟨hacc1.1, hacc1.2.2.2⟩ htk
            | some _ => exact let ⟨d, hdm, _⟩ := htk.meaning; ⟨d, hdm⟩
          rw [hfull_eq] at hdm
          obtain ⟨hd_mod, hd_div, hd_hdr, hd_pay⟩ :=
            ipv4_reassembled_header_eq hdr body ecn.val first d (by omega) (by omega)
              (by have := hok.mtu_le; omega) hecn_rfc.1 hihl hfirst_m (by rw [hbody_len]; exact hdm)
          have hihl_first_nat : first.header.ihl.toNat * 4 = hdr.length := by
            have hm := hfirst_m; unfold ipv4Meaning at hm; dsimp only at hm
            split at hm; swap; · cases hm
            cases hopt : interpretAll _ false true with
            | error _ => rw [hopt] at hm; cases hm
            | ok _ =>
              rw [hopt] at hm; simp only [Option.some.injEq] at hm
              have hieq : first.header.ihl = BitVec.ofNat 4 (v4Ihl (hdr ++ first.payload)) :=
                (congrArg (fun d => d.header.ihl) hm).symm
              rw [hieq, BitVec.toNat_ofNat]
              have h0 : v4Ihl (hdr ++ first.payload) = v4Ihl hdr := by
                unfold v4Ihl byteAt; rw [List.getElem?_append_left (by omega)]
              rw [h0, Nat.mod_eq_of_lt (by unfold v4Ihl; omega)]; exact hihl
          refine ⟨{ s with reasm := r1 }, pr, dg, d, hrun, hheld_top, by rw [hdg_w, hfull_eq]; exact hdm, ?_⟩
          refine Ipv4ReassemblyFields.spec (tdl := sl.total.val) (first := first) (last := last)
              { fragments_ok := hfs_valid, same_datagram := hfs_same, first_mem := hfirst_in,
                first_start := hfirst0, last_mem := hlast_in, last_mf_clear := hlast_mf,
                last_end := hlast_end,
                covered := (fun k hk => (hbody_cov k hk).imp fun _ ⟨hf, h1, h2, _⟩ => ⟨hf, h1, h2⟩),
                fits := (by have := hok.mtu_le; omega), ecn := (by rw [hd_mod]; exact hecn_rfc),
                dscp_eq := hd_div, header_eq := (by rw [← hbody_len]; exact hd_hdr),
                length_eq := (by rw [hd_pay, hbody_len]),
                payload_from := (fun k hk => by rw [hd_pay]; exact hbody_cov k hk) }
    · exact absurd hp1 hpr1_ne1

end IpLayerV4
