import TcpLayerTopHandshakeArriveBase
import TcpLayerTopHandshakeConnOps
import TcpLayerTopHandshakeStatusSetRowStep
import TcpLayerTopHandshakeOnTime
import TcpLayerTopHandshakeOpenListen
import TcpLayerTopDataRelOnTime
import Endpoints

/-! # TcpLayerTopHandshakeOpen: the Timestamps offset and TcpTopRel after setting it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeConnOps
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeTrace
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeOnTime
open TcpLayerTopHandshakeStatusSet
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeOpen
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

theorem ts_offset_spec (key : Std.Array U8 32#usize) (ends : conn.Ends) :
    ∃ v, ts_offset key ends = ok v ∧
      v.val = (tcpTsOffset key
        (match ends.network with
         | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
         | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv)
        (UInt16.ofNat ends.local_port.val)
        (UInt16.ofNat ends.remote_port.val)) % 4294967296 := by
  unfold ts_offset
  have hu16 : ∀ p : U16, (UScalar.mk (UInt16.ofNat p.val).toBitVec : U16) = p := fun p => by
    apply UScalar.eq_of_val_eq
    have hp : p.val < 65536 := by scalar_tac
    exact Nat.mod_eq_of_lt hp
  cases hnet : ends.network with
  | V4 s d =>
    rw [TcpLayerHost.addresses_of_v4, bind_ok, uncurry_apply_pair]
    obtain ⟨v, hv⟩ := EndpointsProofs.ts_offset_hash_total key
      (.V4 (core.num.U32.to_be_bytes s)) ends.local_port
      (.V4 (core.num.U32.to_be_bytes d)) ends.remote_port
    refine ⟨v, hv, ?_⟩
    unfold tcpTsOffset
    rw [hu16 ends.local_port, hu16 ends.remote_port]
    have hca : tcpCoreAddrOf (.v4 s.bv) = .V4 (core.num.U32.to_be_bytes s) ∧
        tcpCoreAddrOf (.v4 d.bv) = .V4 (core.num.U32.to_be_bytes d) := ⟨rfl, rfl⟩
    dsimp only
    rw [hca.1, hca.2]
    have hex : ∃ v', fictionet_core.endpoints.ts_offset_hash
        key (.V4 (core.num.U32.to_be_bytes s)) ends.local_port
        (.V4 (core.num.U32.to_be_bytes d)) ends.remote_port = ok v' := ⟨v, hv⟩
    rw [dite_eq_left hex]
    have hch : Classical.choose hex = v := ok_inj ((Classical.choose_spec hex).symm.trans hv)
    rw [hch, Nat.mod_eq_of_lt (by scalar_tac)]
  | V6 s d =>
    rw [TcpLayerHost.addresses_of_v6, bind_ok, uncurry_apply_pair]
    obtain ⟨v, hv⟩ := EndpointsProofs.ts_offset_hash_total key
      (.V6 (core.num.U128.to_be_bytes s)) ends.local_port
      (.V6 (core.num.U128.to_be_bytes d)) ends.remote_port
    refine ⟨v, hv, ?_⟩
    unfold tcpTsOffset
    rw [hu16 ends.local_port, hu16 ends.remote_port]
    have hca : tcpCoreAddrOf (.v6 s.bv) = .V6 (core.num.U128.to_be_bytes s) ∧
        tcpCoreAddrOf (.v6 d.bv) = .V6 (core.num.U128.to_be_bytes d) := ⟨rfl, rfl⟩
    dsimp only
    rw [hca.1, hca.2]
    have hex : ∃ v', fictionet_core.endpoints.ts_offset_hash
        key (.V6 (core.num.U128.to_be_bytes s)) ends.local_port
        (.V6 (core.num.U128.to_be_bytes d)) ends.remote_port = ok v' := ⟨v, hv⟩
    rw [dite_eq_left hex]
    have hch : Classical.choose hex = v := ok_inj ((Classical.choose_spec hex).symm.trans hv)
    rw [hch, Nat.mod_eq_of_lt (by scalar_tac)]

theorem ts_offset_ok (key : Std.Array U8 32#usize) (ends : conn.Ends) :
    ∃ v, ts_offset key ends = ok v :=
  let ⟨v, hv, _⟩ := ts_offset_spec key ends; ⟨v, hv⟩

theorem rowMatchesInc_set_ts_offset {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (ts_off : U32) (hm : RowMatchesInc lwB lwE l nm row inc) :
    RowMatchesInc lwB lwE l nm { row with incarnation.send_cold := { row.send_cold with ts_offset := ts_off } } inc := by
  cases hm; constructor <;> assumption

private theorem rowMatchesInc_of_set_ts_offset {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (ts_off : U32)
    (hm : RowMatchesInc lwB lwE l nm { row with incarnation.send_cold := { row.send_cold with ts_offset := ts_off } } inc) :
    RowMatchesInc lwB lwE l nm row inc := by
  cases hm; constructor <;> assumption

theorem tcpTopRel_set_ts_offset {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} (ts_off : U32)
    (hRel : TcpTopRel mem laws config key s l h)
    (hslot : SlotSome mem s at_ row)
    (hfields : s'.key = s.key ∧ s'.clock = s.clock ∧ s'.owed = s.owed ∧
      s'.owed_len = s.owed_len ∧ s'.owed_start = s.owed_start ∧ s'.turn = s.turn ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧
      s'.reports_owed = s.reports_owed ∧ s'.advice_owed = s.advice_owed)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hrows_eq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      if j = at_ then ok (some { row with incarnation.send_cold := { row.send_cold with ts_offset := ts_off } })
      else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hts_sync : HasFourTuple row.state →
      let net := match row.ends.network with
        | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
        | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
      ts_off.val = (tcpTsOffset key net (UInt16.ofNat row.ends.local_port.val)
        (UInt16.ofNat row.ends.remote_port.val)) % 4294967296) :
    TcpTopRel mem laws config key s' l h := by
  obtain ⟨hf_key, hf_clk, hf_owed, hf_olen, hf_ost, hf_turn, hf_dm, hf_da, hf_rep, hf_adv⟩ := hfields
  let row' : conn.Conn Bf Rn := { row with incarnation.send_cold := { row.send_cold with ts_offset := ts_off } }
  have hslot_uniq : ∀ r1 r2, SlotSome mem s at_ r1 → SlotSome mem s at_ r2 → r1 = r2 :=
    fun r1 r2 ⟨_, _, _, h1⟩ ⟨_, _, _, h2⟩ => Option.some.inj (ok_inj (h1.symm.trans h2))
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (at_ = j ∧ row' = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt] at hn; rw [hrows_eq j] at hr
      by_cases hja : j = at_
      · subst j; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hja, ↓reduceIte] at hr; exact Or.inr ⟨hja, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · obtain ⟨n0, hn0, hat, _⟩ := hslot
        exact ⟨n0, hcnt.trans hn0, hat, by rw [hrows_eq at_]; simp [row']⟩
      · exact ⟨n, hcnt.trans hn, hj, by rw [hrows_eq j]; simp [hne, hr]⟩
  have hclk' : ClockInv mem laws config.receive_bytes key s' l :=
    { key_eq := hf_key.trans hRel.clock_inv.key_eq
      non_decreasing := hRel.clock_inv.non_decreasing
      clock_eq := by rw [hf_clk]; exact hRel.clock_inv.clock_eq
      host_time_le := by rw [hf_clk]; exact hRel.clock_inv.host_time_le
      owed_cap_pos := by rw [hf_owed]; exact hRel.clock_inv.owed_cap_pos
      owed_cap_ok := by rw [hf_owed]; exact hRel.clock_inv.owed_cap_ok
      owed_len_le := by rw [hf_olen, hf_owed]; exact hRel.clock_inv.owed_len_le
      owed_start_lt := by rw [hf_ost, hf_owed]; exact hRel.clock_inv.owed_start_lt
      turn_bound := fun n hn hpos => by
        rw [hf_turn]; exact hRel.clock_inv.turn_bound n (hcnt.symm.trans hn) hpos
      deferred_clock := by rw [hf_dm, hf_da, hf_clk]; exact hRel.clock_inv.deferred_clock
      row_now_le := fun i r0 hs0 => by
        rw [hf_clk]
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hRel.clock_inv.row_now_le at_ row hslot
        · exact hRel.clock_inv.row_now_le i r0 hs_old
      row_ecn_hold_clock := fun i r0 hs0 => by
        rw [hf_clk]
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hRel.clock_inv.row_ecn_hold_clock at_ row hslot
        · exact hRel.clock_inv.row_ecn_hold_clock i r0 hs_old
      row_fresh_isn := fun i r0 hs0 => by
        rw [hf_clk]
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hRel.clock_inv.row_fresh_isn at_ row hslot
        · exact hRel.clock_inv.row_fresh_isn i r0 hs_old }
  have hhq' : HostQueueInv mem laws s' l :=
    { owed_match := by
        obtain ⟨ost, host, hlen, hring, hnd, hab1, hab2⟩ := hRel.host_queue.owed_match
        refine ⟨ost, host, by rw [hf_olen]; exact hlen,
          by rw [hf_olen, hf_owed, hf_ost]; exact hring, hnd, ?_, ?_⟩
        · intro nm entry hmem
          obtain ⟨i, r0, e0, sq, tos, hop, tp, tv, te, hs0, hnm, hrst, hm⟩ := hab1 nm entry hmem
          by_cases hia : i = at_
          · subst i
            have r0_eq : r0 = row := hslot_uniq r0 row hs0 hslot
            subst r0_eq
            exact ⟨at_, row', e0, sq, tos, hop, tp, tv, te,
              (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hnm, hrst, hm⟩
          · exact ⟨i, r0, e0, sq, tos, hop, tp, tv, te,
              (hslot_cases i r0).mpr (Or.inr ⟨hia, hs0⟩), hnm, hrst, hm⟩
        · intro i r0 e0 sq tos hop tp tv te hs0 hrst
          rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
          · exact hab2 at_ row e0 sq tos hop tp tv te hslot hrst
          · exact hab2 i r0 e0 sq tos hop tp tv te hs_old hrst
      deferred_rows_sync := fun ⟨i, r0, hs0, hne, hcd⟩ => by
        rw [hf_dm]
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hRel.host_queue.deferred_rows_sync ⟨at_, row, hslot, hne, hcd⟩
        · exact hRel.host_queue.deferred_rows_sync ⟨i, r0, hs_old, hne, hcd⟩
      deferred_row_logged := fun i r0 hs0 hne hcd => by
        rw [hf_da]
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hRel.host_queue.deferred_row_logged at_ row hslot hne hcd
        · exact hRel.host_queue.deferred_row_logged i r0 hs_old hne hcd
      deferred_tw_live := fun i r0 hs0 hne hcd => by
        rw [hf_da]
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · deferred_tw (hRel.host_queue.deferred_tw_live at_ row hslot hne hcd)
        · deferred_tw (hRel.host_queue.deferred_tw_live i r0 hs_old hne hcd)
      deferred_owed_imp := by rw [hf_dm, hf_olen]; exact hRel.host_queue.deferred_owed_imp
      deferred_mask_bits := by rw [hf_dm]; exact hRel.host_queue.deferred_mask_bits
      deferred_at_far := by rw [hf_dm, hf_da]; exact hRel.host_queue.deferred_at_far
      reports_owed_sound := fun hf i r0 hs0 => by
        rw [hf_rep] at hf
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hRel.host_queue.reports_owed_sound hf at_ row hslot
        · exact hRel.host_queue.reports_owed_sound hf i r0 hs_old
      advice_owed_sound := fun hf i r0 hs0 => by
        rw [hf_adv] at hf
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hRel.host_queue.advice_owed_sound hf at_ row hslot
        · exact hRel.host_queue.advice_owed_sound hf i r0 hs_old
      pending_reports_match := by
        obtain ⟨prs, hprs, hnd, hiff1, hiff2⟩ := hRel.host_queue.pending_reports_match
        refine ⟨prs, hprs, hnd, ?_, ?_⟩
        · intro i r0 hs0
          rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
          · exact hiff1 at_ row hslot
          · exact hiff1 i r0 hs_old
        · intro nm rep; rw [hiff2 nm rep]; constructor
          · rintro ⟨i, r0, hs0, hnm, hmem⟩
            by_cases hia : i = at_
            · subst i
              have r0_eq : r0 = row := hslot_uniq r0 row hs0 hslot
              subst r0_eq
              exact ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hnm, hmem⟩
            · exact ⟨i, r0, (hslot_cases i r0).mpr (Or.inr ⟨hia, hs0⟩), hnm, hmem⟩
          · rintro ⟨i, r0, hs0, hnm, hmem⟩
            rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
            · exact ⟨at_, row, hslot, hnm, hmem⟩
            · exact ⟨i, r0, hs_old, hnm, hmem⟩ }
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hact_iff : ∀ i r0 inc, ActiveRowInc mem laws s' cs l i r0 inc ↔
      (at_ = i ∧ row' = r0 ∧ ActiveRowInc mem laws s cs l at_ row inc) ∨
      (i ≠ at_ ∧ ActiveRowInc mem laws s cs l i r0 inc) := by
    intro i r0 inc; constructor
    · rintro ⟨hs0, hne, hgl, hm⟩
      rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨hia, hs_old⟩
      · exact Or.inl ⟨rfl, rfl, hslot, hne, hgl, rowMatchesInc_of_set_ts_offset ts_off hm⟩
      · exact Or.inr ⟨hia, hs_old, hne, hgl, hm⟩
    · rintro (⟨rfl, rfl, _, hne, hgl, hm⟩ | ⟨hia, hs_old, hne, hgl, hm⟩)
      · exact ⟨(hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hne, hgl, rowMatchesInc_set_ts_offset ts_off hm⟩
      · exact ⟨(hslot_cases i r0).mpr (Or.inr ⟨hia, hs_old⟩), hne, hgl, hm⟩
  have howns_iff : ∀ nm inc, ActiveRowOwns mem laws s' l nm inc ↔ ActiveRowOwns mem laws s l nm inc := by
    intro nm inc; constructor
    · rintro ⟨i, r0, hs0, hne, hnm, hm⟩
      rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
      · exact ⟨at_, row, hslot, hne, hnm, rowMatchesInc_of_set_ts_offset ts_off hm⟩
      · exact ⟨i, r0, hs_old, hne, hnm, hm⟩
    · rintro ⟨i, r0, hs0, hne, hnm, hm⟩
      by_cases hia : i = at_
      · subst i
        have r0_eq : r0 = row := hslot_uniq r0 row hs0 hslot
        subst r0_eq
        exact ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hne, hnm,
          rowMatchesInc_set_ts_offset ts_off hm⟩
      · exact ⟨i, r0, (hslot_cases i r0).mpr (Or.inr ⟨hia, hs0⟩), hne, hnm, hm⟩
  have hrows' : RowsInv mem laws config key s' cs l :=
    { count_ok := by rw [hcnt]; exact hrows.count_ok
      gen_mono := fun i r0 g hs0 hmem => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.gen_mono at_ row g hslot hmem
        · exact hrows.gen_mono i r0 g hs_old hmem
      cold_mask_sound := fun i r0 hs0 => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.cold_mask_sound at_ row hslot
        · exact hrows.cold_mask_sound i r0 hs_old
      live_no_reset := fun i r0 hs0 hne => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.live_no_reset at_ row hslot hne
        · exact hrows.live_no_reset i r0 hs_old hne
      live_no_close_report := fun i r0 hs0 hne => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.live_no_close_report at_ row hslot hne
        · exact hrows.live_no_close_report i r0 hs_old hne
      est_fin_none := fun i r0 hs0 established => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.est_fin_none at_ row hslot established
        · exact hrows.est_fin_none i r0 hs_old established
      est_recv_fin := fun i r0 hs0 established => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.est_recv_fin at_ row hslot established
        · exact hrows.est_recv_fin i r0 hs_old established
      rx_shift_eq := fun i r0 hs0 => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.rx_shift_eq at_ row hslot
        · exact hrows.rx_shift_eq i r0 hs_old
      retrans_limits_wf := fun i r0 hs0 => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.retrans_limits_wf at_ row hslot
        · exact hrows.retrans_limits_wf i r0 hs_old
      syn_una_iss_sync := fun i r0 hs0 hft => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.syn_una_iss_sync at_ row hslot hft
        · exact hrows.syn_una_iss_sync i r0 hs_old hft
      ts_offset_sync := fun i r0 hs0 hft => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hts_sync hft
        · exact hrows.ts_offset_sync i r0 hs_old hft
      receive_shift_sync := fun i r0 hs0 hft => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.receive_shift_sync at_ row hslot hft
        · exact hrows.receive_shift_sync i r0 hs_old hft
      pre_sync_clean := fun i r0 hs0 => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.pre_sync_clean at_ row hslot
        · exact hrows.pre_sync_clean i r0 hs_old
      send_max_le_buf := fun i r0 hs0 hft => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.send_max_le_buf at_ row hslot hft
        · exact hrows.send_max_le_buf i r0 hs_old hft
      reopen_no_syn_data := hrows.reopen_no_syn_data
      all_syns_ws := hrows.all_syns_ws
      listen_start_clean := hrows.listen_start_clean
      slot_wf := fun i r0 hs0 => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · have hw := hrows.slot_wf at_ row hslot
          refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
          · intro hli
            obtain ⟨hwk, inc, hgl, hm, hg⟩ := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hli
            exact ⟨hwk, inc, hgl, rowMatchesInc_set_ts_offset ts_off hm, hg⟩
          · intro hft
            have hwf := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
              h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
              inc, hgl, hm, hg⟩ := hwf
            exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
              h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
              inc, hgl, rowMatchesInc_set_ts_offset ts_off hm, hg⟩
        · exact hrows.slot_wf i r0 hs_old
      closed_inc_ended := fun nm hnm inc hinc hnot =>
        hrows.closed_inc_ended nm hnm inc hinc (fun h => hnot ((howns_iff nm inc).mpr h))
      unique_tcb := fun i j r1 r2 hij hs1 hs2 hft1 hft2 => by
        rcases (hslot_cases i r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1'⟩ <;>
        rcases (hslot_cases j r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2'⟩
        · exact False.elim (hij rfl)
        · exact hrows.unique_tcb at_ j row r2 hij hslot hs2' hft1 hft2
        · exact hrows.unique_tcb i at_ r1 row hij hs1' hslot hft1 hft2
        · exact hrows.unique_tcb i j r1 r2 hij hs1' hs2' hft1 hft2
      unique_listen := fun i j r1 r2 hij hs1 hs2 h1 h2 hp => by
        rcases (hslot_cases i r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1'⟩ <;>
        rcases (hslot_cases j r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2'⟩
        · exact False.elim (hij rfl)
        · exact hrows.unique_listen at_ j row r2 hij hslot hs2' h1 h2 hp
        · exact hrows.unique_listen i at_ r1 row hij hs1' hslot h1 h2 hp
        · exact hrows.unique_listen i j r1 r2 hij hs1' hs2' h1 h2 hp
      reopen_saved_sync := fun i r0 inc ha hftw => by
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hrows.reopen_saved_sync at_ row inc ha0 hftw
        · exact hrows.reopen_saved_sync i r0 inc ha0 hftw }
  have hnb' : NotBeforeInv mem laws s' cs l :=
    { rto_floor := fun i r0 inc ha hrt => by
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hnb.rto_floor at_ row inc ha0 hrt
        · exact hnb.rto_floor i r0 inc ha0 hrt
      persist_floor := fun i r0 inc ha hpt => by
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hnb.persist_floor at_ row inc ha0 hpt
        · exact hnb.persist_floor i r0 inc ha0 hpt
      persist_at_una := fun i r0 inc ha => by
        rw [hf_clk]
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hnb.persist_at_una at_ row inc ha0
        · exact hnb.persist_at_una i r0 inc ha0
      time_wait_exact := fun i r0 inc ha htw => by
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hnb.time_wait_exact at_ row inc ha0 htw
        · exact hnb.time_wait_exact i r0 inc ha0 htw
      time_wait_only := fun i r0 hs0 hne => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hnb.time_wait_only at_ row hslot hne
        · exact hnb.time_wait_only i r0 hs_old hne
      user_timeout_valid := fun i r0 hs0 hut => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hnb.user_timeout_valid at_ row hslot hut
        · exact hnb.user_timeout_valid i r0 hs_old hut
      idle_positive_and_eligible := fun i r0 hs0 hid => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hnb.idle_positive_and_eligible at_ row hslot hid
        · exact hnb.idle_positive_and_eligible i r0 hs_old hid
      idle_deadlines_exact := fun i r0 hs0 => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hnb.idle_deadlines_exact at_ row hslot
        · exact hnb.idle_deadlines_exact i r0 hs_old
      rtt_min_floor := fun i r0 hs0 => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hnb.rtt_min_floor at_ row hslot
        · exact hnb.rtt_min_floor i r0 hs_old
      timers_wake_eq := fun i r0 hs0 => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hnb.timers_wake_eq at_ row hslot
        · exact hnb.timers_wake_eq i r0 hs_old }
  have hdue' : DueInv mem laws s' cs l :=
    { owed_conn_replies := fun i r0 inc ha how => by
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hdue.owed_conn_replies at_ row inc ha0 how
        · exact hdue.owed_conn_replies i r0 inc ha0 how
      active_open_syn_due := fun i r0 inc ha hst hne => by
        rw [hf_clk]
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hdue.active_open_syn_due at_ row inc ha0 hst hne
        · exact hdue.active_open_syn_due i r0 inc ha0 hst hne
      fin_queued_ready := fun i r0 inc ha h1 h2 h3 hfree => by
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hdue.fin_queued_ready at_ row inc ha0 h1 h2 h3 hfree
        · exact hdue.fin_queued_ready i r0 inc ha0 h1 h2 h3 hfree
      ack_deadline_armed := fun i r0 inc idx rx ha h1 h2 h3 => by
        rw [hf_clk]
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hdue.ack_deadline_armed at_ row inc idx rx ha0 h1 h2 h3
        · exact hdue.ack_deadline_armed i r0 inc idx rx ha0 h1 h2 h3
      unacked_rto_armed := fun i r0 inc t0 ha he => by
        rw [hf_clk]
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hdue.unacked_rto_armed at_ row inc t0 ha0 he
        · exact hdue.unacked_rto_armed i r0 inc t0 ha0 he
      unacked_retransmit_armed := fun i r0 inc ha hlt => by
        rw [hf_clk]
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hdue.unacked_retransmit_armed at_ row inc ha0 hlt
        · exact hdue.unacked_retransmit_armed i r0 inc ha0 hlt
      zwp_armed := fun i r0 inc b ha hw hb => by
        rw [hf_clk]
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hdue.zwp_armed at_ row inc b ha0 hw hb
        · exact hdue.zwp_armed i r0 inc b ha0 hw hb
      fin_queued_progress := fun i r0 inc ha hfq => by
        rw [hf_clk]
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hdue.fin_queued_progress at_ row inc ha0 hfq
        · exact hdue.fin_queued_progress i r0 inc ha0 hfq
      unsent_progress := fun i r0 inc ha hft hns hb hu => by
        rw [hf_clk]
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hdue.unsent_progress at_ row inc ha0 hft hns hb hu
        · exact hdue.unsent_progress i r0 inc ha0 hft hns hb hu
      pending_reset_tracked := fun i r0 hs0 hrst => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hdue.pending_reset_tracked at_ row hslot hrst
        · exact hdue.pending_reset_tracked i r0 hs_old hrst
      pending_report_pullable := fun i r0 inc ha hnp => by
        rw [hf_rep]
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hdue.pending_report_pullable at_ row inc ha0 hnp
        · exact hdue.pending_report_pullable i r0 inc ha0 hnp }
  exact ⟨hRel.kept, hclk', hhq', ⟨cs, hreads, hrows', hnb', hdue'⟩, hRel.no_wire_close, hRel.no_rtt_cleared,
  hRel.open_first⟩

end TcpLayerTopHandshakeOpen
