import FictionetLayerTcp
import TcpLayer.Effect.Tcp.LayerUnsentNotRow
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Reset.DroppedResetRel
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.SendOfOwed
import TcpLayer.Effect.Tcp.SendOfWith
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Effect.Tcp.WriteReset
import TcpLayer.Lemmas.Queue.QueuedBytes
import TcpLayer.Effect.Tcp.OwedWireLen
import TcpLayer.Lemmas.Queue.WriteOwed
import TcpLayer.Lemmas.Queue.WithCookieSentAt
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersChosen (deferRow deferred_chosen_reset deferred_chosen_row)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock clockAt clockAt_val)
open TcpLayerTopRecoverable (onTime_of_rel_same_host ackDeferredBelow_append_right)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersReset

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Deferred

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `Layer.deferred` when `s.prepared = Prepared.Reset` and `0 < s.owed_len.val`.
Requires `s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now` (maintained by
`Tcp.choose_len`, which calls `clear_deferred` whenever `effNow > s.deferred_at`).
At the clock's ceiling the head reply is dropped (`dropped_reset_rel`). -/
theorem deferred_reset_rel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hp : s.prepared = Prepared.Reset)
    (howed_pos : 0 < s.owed_len.val)
    (hdef_at : s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now) :
    ∃ s'' es, (tcpTakes mem).LayerInst.deferred s now = ok s'' ∧
      TcpTopRel mem laws config key cookieKey deviceMtu s'' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
  by_cases hbelow : (effNow s now).val < seq.FAR.val - 1
  swap
  · obtain ⟨s'', hdef, hRel'', hAt, hOn, -⟩ := dropped_reset_rel now hRel hp howed_pos (by omega)
    exact ⟨s'', _, hdef, hRel'', hAt, hOn⟩
  obtain ⟨hRel1, hAt, hOn⟩ := step_clock_rel (mem := mem) (laws := laws) (config := config) (key := key) now hRel
  set es : List (CallsEv Msg) := if clockAt now > s.clock then [.clockTick (clockAt now).val] else []
  let s1 := stepped s now
  let s'' : Tcp M Bf Rn Rw Ow :=
    { s1 with
      prepared := Prepared.Nothing,
      deferred_mask := s.deferred_mask ||| DEFERRED_OWED,
      deferred_at := effNow s now }
  have hdef_eq : (tcpTakes mem).LayerInst.deferred s now = ok s'' :=
    deferred_chosen_reset mem s now hp hbelow
  refine ⟨s'', es, hdef_eq, ?_, hAt, hOn⟩
  obtain ⟨cs, hR1, hRows1, hnb1, hdue1⟩ := hRel1.witness
  have hci1 := hRel1.clock_inv
  have hq1 := hRel1.host_queue
  have hs1_rows : s1.rows = s.rows := by unfold s1 stepped; split <;> rfl
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by unfold s1 stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by unfold s1 stepped; split <;> rfl
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 stepped; split <;> rfl
  have hs1_clk : s1.clock = effNow s now := stepped_clock s now
  have hRel'' : TcpTopRel mem laws config key cookieKey deviceMtu s'' (l ++ es) h :=
    { kept := hRel1.kept
      clock_inv := by
        refine hci1.frame [.deferredMask, .deferredAt] ?_ ?_
        · clock_same
        · clock_rest
          case deferred_clock => intro _; change (effNow s now).val ≤ s1.clock.val; rw [hs1_clk]
      host_queue :=
        { owed_match := hq1.owed_match
          deferred_rows_sync := fun hex => by
            have h1 := hq1.deferred_rows_sync hex
            rw [hs1_dm] at h1
            exact or_deferred_owed_and_rows_ne_of s.deferred_mask h1
          deferred_row_logged := fun i row hs hst hbit => by
            have h1 := hq1.deferred_rows_sync ⟨i, row, hs, hst, hbit⟩
            rw [hs1_dm] at h1
            have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
              apply h1; rw [h0]
              apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
            have hlog := hq1.deferred_row_logged i row hs hst hbit
            rw [hs1_da, hdef_at hdm_ne] at hlog
            exact hlog
          deferred_timers := fun i row hs hst hbit => by
            have h1 := hq1.deferred_rows_sync ⟨i, row, hs, hst, hbit⟩
            rw [hs1_dm] at h1
            have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
              apply h1; rw [h0]
              apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
            have hlog := hq1.deferred_timers i row hs hst hbit
            rw [hs1_da, hdef_at hdm_ne] at hlog
            exact hlog
          deferred_owed_imp := fun _ => by change 0 < s1.owed_len.val; rw [hs1_ol]; exact howed_pos
          deferred_mask_bits := deferred_mask_bits_or_owed s.deferred_mask
            (by rw [← hs1_dm]; exact hq1.deferred_mask_bits)
          deferred_at_far := fun h0 => absurd h0 (or_deferred_owed_ne_zero s.deferred_mask)
          reports_owed_sound := hq1.reports_owed_sound
          advice_owed_sound := hq1.advice_owed_sound
          pending_reports_match := hq1.pending_reports_match }
      witness := ⟨cs, hR1,
        by
          have h := rowsInv_same_host_same_rows (s := s1) (s' := s'') (l := l ++ es) (es := [])
            rfl (by simp) (by intro hr; simpa using hr) hRows1
          simpa using h,
        notBeforeInv_same_host_same_rows (s := s1) (s' := s'') rfl (le_refl _) rfl hnb1,
        by
          have h := dueInv_same_host_same_rows (s := s1) (s' := s'') (l := l ++ es) (es := [])
            rfl (le_refl _) (by simp) hdue1
          simpa using h⟩
      only_logged := hRel1.only_logged
      opened := hRel1.opened }
  exact hRel''

end Deferred

section EmitUnsentReset

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Exact field projection of `send_of_owed o len` for any `len.val ≤ 4294967295`. -/
theorem send_of_owed_fields (o : Owed) (len : Usize) (hlen : len.val ≤ 4294967295)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (h : send_of_owed o len = ok rq) :
    tcpToAddr rq.source = (match o.ends.network with
      | .V4 l _ => AddressesRoutes.Address.v4 l.bv
      | .V6 l _ => AddressesRoutes.Address.v6 l.bv) ∧
    tcpToAddr rq.destination = (match o.ends.network with
      | .V4 _ r => AddressesRoutes.Address.v4 r.bv
      | .V6 _ r => AddressesRoutes.Address.v6 r.bv) ∧
    rq.protocol = 6#u8 ∧
    rq.tos = o.tos ∧
    rq.hop_limit = o.hop_limit ∧
    rq.df_mode = .Want ∧
    rq.payload.val = len.val := by
  simp only [TcpEffect.send_of_owed_eq, TcpEffect.send_of_with_eq] at h
  have hlen_ok : ∃ len32 : U32,
      fictionet_interface_datagrams.length len = ok len32 ∧ len32.val = len.val := by
    unfold fictionet_interface_datagrams.length
    simp only [lift, bind_ok]
    have h32 : core.num.U32.MAX.val = 4294967295 := rfl
    have hlt_u32 : core.num.U32.MAX.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [h32]; change 4294967295 < 2 ^ System.Platform.numBits
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
    have hmax : (UScalar.cast UScalarTy.Usize core.num.U32.MAX).val = 4294967295 := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt hlt_u32, h32]
    split
    · exfalso; rename_i hlt
      have hgt : (UScalar.cast UScalarTy.Usize core.num.U32.MAX).val < len.val := hlt
      omega
    · refine ⟨UScalar.cast UScalarTy.U32 len, rfl, ?_⟩
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by change len.val < 2 ^ 32; omega)
  obtain ⟨len32, hlen32, hlen32_v⟩ := hlen_ok
  cases hn : o.ends.network with
  | V4 l r =>
    rw [hn, TcpLayerHost.addresses_of_v4, bind_ok] at h
    simp only [uncurry_apply_pair, hlen32, bind_ok] at h
    obtain rfl := ok_inj h
    exact ⟨tcpToAddr_v4_be l, tcpToAddr_v4_be r, by rewrite [PROTOCOL_eq]; rfl, rfl, rfl, rfl, hlen32_v⟩
  | V6 l r =>
    rw [hn, TcpLayerHost.addresses_of_v6, bind_ok] at h
    simp only [uncurry_apply_pair, hlen32, bind_ok] at h
    obtain rfl := ok_inj h
    exact ⟨tcpToAddr_v6_be l, tcpToAddr_v6_be r, by rewrite [PROTOCOL_eq]; rfl, rfl, rfl, rfl, hlen32_v⟩

private theorem write_reset_exact (s : Tcp M Bf Rn Rw Ow) (out : Slice U8)
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (hlen : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length)
    (hpos : 0 < s.owed_len.val)
    (hout : out.length =
      (TcpEffect.wireLen (((owedLaw laws).view s.owed).val[s.owed_start.val]'hstart)).val) :
    let cap := ((owedLaw laws).view s.owed).length
    let o := ((owedLaw laws).view s.owed).val[s.owed_start.val]'hstart
    let net := match o.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
    ∃ (a d : Usize) (out' : Slice U8) (r : TcpProtoSpec.Segment),
      Tcp.write_reset mem s out =
        ok (owedWritten o ({ s with owed_start := a, owed_len := d,
                                    deferred_mask := s.deferred_mask &&& ~~~DEFERRED_OWED,
                                    deferred_at := popDeferredAt s } : Tcp M Bf Rn Rw Ow), out') ∧
      a.val = (s.owed_start.val + 1) % cap ∧
      d.val = s.owed_len.val - 1 ∧
      a.val < cap ∧
      out'.length = (TcpEffect.wireLen o).val ∧
      tcpOcts out'.val = TcpProtoSpec.WireRoundTrip.encode net r ∧
      r.header.srcPort = UInt16.ofNat o.ends.local_port.val ∧
      r.header.dstPort = UInt16.ofNat o.ends.remote_port.val ∧
      r.header.seq = UInt32.ofNat o.seq.val ∧
      r.header.ack = UInt32.ofNat o.ack.val ∧
      r.header.flags = TcpProtoSpec.Flags.ofNat o.flags.val ∧
      r.header.window = 0 ∧
      r.header.urgent = 0 ∧
      r.options = owedOptions o ∧
      r.data = [] := by
  obtain ⟨o, a, d, htake, ho, hav, hdv, halt⟩ := take_owed_exact (mem := mem) (laws := laws) s hstart hlen hpos
  rw [← ho] at hout ⊢
  obtain ⟨out', r, hwr, hlen', henc_eq, -, hsp, hdp, hsq, hak, hfl, hwn, hur, hop, hdt⟩ :=
    write_reset_of_take_owed out htake hout
  exact ⟨a, d, out', r, hwr, hav, hdv, halt, hlen', henc_eq, hsp, hdp, hsq, hak, hfl, hwn, hur, hop, hdt⟩

/-- `Layer.emit` on `Prepared.Reset` (unconditional, both 20-byte and 32-byte TS resets). -/
theorem emit_reset_rel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rq : fictionet_interface_datagrams.IpSend U32 Unit) (out : Slice U8)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hp : s.prepared = Prepared.Reset)
    (hpos : 0 < s.owed_len.val)
    (hrq : send_of_owed (((owedLaw laws).view s.owed).val[s.owed_start.val]'hRel.clock_inv.owed_start_lt)
      (TcpEffect.wireLen (((owedLaw laws).view s.owed).val[s.owed_start.val]'hRel.clock_inv.owed_start_lt)) = ok rq)
    (hout : out.length =
      (TcpEffect.wireLen (((owedLaw laws).view s.owed).val[s.owed_start.val]'hRel.clock_inv.owed_start_lt)).val) :
    ∃ s'' out' es, (tcpTakes mem).LayerInst.emit s now out = ok (s'', out') ∧
      out'.length =
        (TcpEffect.wireLen (((owedLaw laws).view s.owed).val[s.owed_start.val]'hRel.clock_inv.owed_start_lt)).val ∧
      TcpTopRel mem laws config key cookieKey deviceMtu s'' (l ++ es) (h ++ [.down (.unit rq out'.val)]) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  let s1 := stepped s now
  have hs1_ow : s1.owed = s.owed := by unfold s1 stepped; split <;> rfl
  have hs1_os : s1.owed_start = s.owed_start := by unfold s1 stepped; split <;> rfl
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 stepped; split <;> rfl
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by unfold s1 stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by unfold s1 stepped; split <;> rfl
  have hs1_prep : s1.prepared = Prepared.Reset := by unfold s1 stepped; split <;> exact hp
  have hs1_pop : popDeferredAt s1 = popDeferredAt s := by unfold popDeferredAt; rw [hs1_dm, hs1_da]
  have hstart1 : s1.owed_start.val < ((owedLaw laws).view s1.owed).length := by
    rw [hs1_ow, hs1_os]; exact hci.owed_start_lt
  have hlen1 : s1.owed_len.val ≤ ((owedLaw laws).view s1.owed).length := by
    rw [hs1_ow, hs1_ol]; exact hci.owed_len_le
  have hpos1 : 0 < s1.owed_len.val := by rw [hs1_ol]; exact hpos
  have ho_eq : ((owedLaw laws).view s1.owed).val[s1.owed_start.val]'hstart1 =
      ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt := by
    simp only [hs1_ow, hs1_os]
  obtain ⟨a, d, out', r, hwr, hav, hdv, halt, hlen', henc_eq, hsp, hdp, hsq, hak, hfl, hwn, hur, hop, hdt⟩ :=
    write_reset_exact (mem := mem) (laws := laws) s1 out hstart1 hlen1 hpos1 (by rw [ho_eq]; exact hout)
  rw [hs1_os, hs1_ow] at hav
  rw [hs1_ol] at hdv
  rw [hs1_ow] at halt
  rw [ho_eq] at hlen' henc_eq hsp hdp hsq hak hfl hop hwr
  set o := ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt
  let sT : Tcp M Bf Rn Rw Ow :=
    { s1 with
      owed_start := a, owed_len := d,
      deferred_mask := s.deferred_mask &&& ~~~DEFERRED_OWED,
      deferred_at := popDeferredAt s }
  let s'' : Tcp M Bf Rn Rw Ow := { owedWritten o sT with prepared := Prepared.Nothing }
  have hemit : (tcpTakes mem).LayerInst.emit s now out = ok (s'', out') := by
    change Tcp.write_chosen mem s now out = ok (s'', out')
    simp only [TcpEffect.Tcp.write_chosen_eq]
    rw [step_clock_eq, bind_ok]
    have hsp' : (stepped s now).prepared = Prepared.Reset := hs1_prep
    simp only [uncurry_apply_pair, hsp']
    rw [hwr, bind_ok]
    simp only [uncurry_apply_pair, hs1_dm, hs1_pop]
    rfl
  obtain ⟨ost, host_eq, host_len, host_rep, -⟩ := hq.owed_match
  have hrep_ne : ost.replies ≠ [] := by intro h0; rw [h0] at host_len; simp at host_len; omega
  rcases List.exists_cons_of_ne_nil hrep_ne with ⟨entry, rest, hrep_eq⟩
  obtain ⟨item0, ent0, hitem0, hent0, hmatch⟩ := host_rep 0 hpos
  have hidx0 : (s.owed_start.val + 0) % ((owedLaw laws).view s.owed).length = s.owed_start.val := by
    rw [Nat.add_zero, Nat.mod_eq_of_lt hci.owed_start_lt]
  rw [hidx0, List.getElem?_eq_getElem hci.owed_start_lt] at hitem0
  obtain rfl := Option.some.inj hitem0
  rw [hrep_eq] at hent0
  obtain rfl := Option.some.inj hent0
  have hlen_u_le : (TcpEffect.wireLen o).val ≤ 4294967295 :=
    Nat.le_trans (wireLen_le o) (by decide)
  obtain ⟨hrq_src, hrq_dst, hrq_proto, hrq_tos, hrq_hop, hrq_df, hrq_pay⟩ :=
    send_of_owed_fields o _ hlen_u_le rq hrq
  have hrq_pay' : rq.payload.val = (TcpEffect.wireLen o).val := hrq_pay
  have hclk_le : s.clock.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_right _ _
  have hprs_ex : ∃ prs, pendingReports l = some prs := by
    obtain ⟨prs, hprs, -⟩ := hq.pending_reports_match; exact ⟨prs, hprs⟩
  obtain ⟨prs, hprs⟩ := hprs_ex
  cases entry with
  | reply arr seg bs =>
    have ha_dst := hmatch.destination
    have ha_src := hmatch.source
    have ho_tos := hmatch.zero_tos
    have ho_hop := hmatch.no_hop_limit
    have hseg_sp := hmatch.source_port
    have hseg_dp := hmatch.destination_port
    have hseg_sq := hmatch.sequence
    have hseg_ak := hmatch.acknowledgment
    have hseg_fl := hmatch.flags
    have hseg_wn := hmatch.window
    have hseg_ur := hmatch.urgent
    have hseg_dt := hmatch.payload
    have hseg_op := hmatch.options
    have hbs_eq := hmatch.bytes
    let ev : CallsEv Msg := .sendReply (effNow s now).val arr seg bs
    have hocts_eq : tcpOcts out'.val = bs := by
      rw [henc_eq, hbs_eq]
      exact encode_eq_of_fields _ r seg (hsp.trans hseg_sp.symm) (hdp.trans hseg_dp.symm)
        (hsq.trans hseg_sq.symm) (hak.trans hseg_ak.symm) (hfl.trans hseg_fl.symm)
        (hwn.trans hseg_wn.symm) (hur.trans hseg_ur.symm) (hop.trans hseg_op.symm) (hdt.trans hseg_dt.symm)
    have hstep : HostCalls.owedStep ost ev = some { ost with replies := rest } := by
      simp [HostCalls.owedStep, ev, hrep_eq]
    have hnd : NonDecreasing (l ++ [ev]) :=
      nonDecreasing_append_singleton hci.non_decreasing
        (fun e he ta hta => le_trans (calls_time_le_clock hci e he ta hta) hclk_le) rfl
    have hKept' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ [ev])
        (h ++ [.down (.unit rq out'.val)]) :=
      kept_append_down_unit hRel.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
        (by
          simp only [tcpReading]
          exact ⟨hrq_src.trans ha_dst.symm, hrq_dst.trans ha_src.symm, hrq_proto,
            by rw [hrq_pay', ← hlen'], hocts_eq⟩)
        ⟨{ ost with replies := rest }, by unfold owedState at host_eq ⊢; rw [owedFrom_append, host_eq]; simp [owedFrom, hstep]⟩
        ⟨prs, by unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl⟩
        hnd
    obtain ⟨hRel'', hAt, hOn⟩ := pop_owed_rel_core (mem := mem) (laws := laws) (config := config) (key := key)
      now a d ev ost (.reply arr seg bs) rest hRel hpos hav hdv halt host_eq hrep_eq hstep
      rfl (by simp [toHostLog, ev]) (fun _ => rfl) hKept'
      (recoverable_back_of_own ⟨rfl, rfl⟩ rfl (by rw [← hci.clock_eq]; exact hclk_le))
    exact ⟨s'', out', [ev], hemit, hlen', TcpTopRel.owed_written (o := o) (sT := sT) hRel'', hAt, hOn⟩
  | conn src' dst' tx more =>
    have hsrc' := hmatch.source
    have hdst' := hmatch.destination
    have hds := hmatch.diffserv
    have htl := hmatch.ttl
    have hseg_sp := hmatch.source_port
    have hseg_dp := hmatch.destination_port
    have hseg_sq := hmatch.sequence
    have hseg_ak := hmatch.acknowledgment
    have hseg_fl := hmatch.flags
    have hseg_wn := hmatch.window
    have hseg_ur := hmatch.urgent
    have hseg_dt := hmatch.payload
    have hseg_op := OwedConnMatches.options_owed hmatch
    have hbs_eq := hmatch.bytes
    have hdf := hmatch.dont_fragment
    have hect := hmatch.ect
    let ev : CallsEv Msg := .sendConnReply (effNow s now).val src' dst' tx more
    have hocts_eq : tcpOcts out'.val = tx.bytes := by
      rw [henc_eq, hbs_eq]
      exact encode_eq_of_fields _ r tx.seg (hsp.trans hseg_sp.symm) (hdp.trans hseg_dp.symm)
        (hsq.trans hseg_sq.symm) (hak.trans hseg_ak.symm) (hfl.trans hseg_fl.symm)
        (hwn.trans hseg_wn.symm) (hur.trans hseg_ur.symm) (hop.trans hseg_op.symm) (hdt.trans hseg_dt.symm)
    have hstep : HostCalls.owedStep ost ev = some { ost with replies := rest } := by
      simp [HostCalls.owedStep, ev, hrep_eq]
    have hnd : NonDecreasing (l ++ [ev]) :=
      nonDecreasing_append_singleton hci.non_decreasing
        (fun e he ta hta => le_trans (calls_time_le_clock hci e he ta hta) hclk_le) rfl
    have hKept' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ [ev])
        (h ++ [.down (.unit rq out'.val)]) :=
      kept_append_down_unit hRel.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
        (by
          simp only [tcpReading]
          exact ⟨hrq_src.trans hsrc'.symm, hrq_dst.trans hdst'.symm, hrq_proto,
            by simpa [hdf] using hrq_df, by rw [hrq_tos]; exact hds,
            fun v hv => htl v (by rw [← hrq_hop]; exact hv),
            by rw [hrq_tos]; exact hect.symm, by rw [hrq_pay', ← hlen'], hocts_eq⟩)
        ⟨{ ost with replies := rest }, by unfold owedState at host_eq ⊢; rw [owedFrom_append, host_eq]; simp [owedFrom, hstep]⟩
        ⟨prs, by unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl⟩
        hnd
    obtain ⟨hRel'', hAt, hOn⟩ := pop_owed_rel_core (mem := mem) (laws := laws) (config := config) (key := key)
      now a d ev ost (.conn src' dst' tx more) rest hRel hpos hav hdv halt host_eq hrep_eq hstep
      rfl (by simp [toHostLog, ev]) (fun _ => rfl) hKept'
      (recoverable_back_of_own ⟨rfl, rfl⟩ rfl (by rw [← hci.clock_eq]; exact hclk_le))
    exact ⟨s'', out', [ev], hemit, hlen', TcpTopRel.owed_written (o := o) (sT := sT) hRel'', hAt, hOn⟩

/-- `Layer.unsent` on `Prepared.Reset` (unconditional, both 20-byte and 32-byte TS resets). -/
theorem unsent_reset_rel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rq : fictionet_interface_datagrams.IpSend U32 Unit) (f : Nr)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hp : s.prepared = Prepared.Reset)
    (hpos : 0 < s.owed_len.val)
    (hrq : send_of_owed (((owedLaw laws).view s.owed).val[s.owed_start.val]'hRel.clock_inv.owed_start_lt)
      (TcpEffect.wireLen (((owedLaw laws).view s.owed).val[s.owed_start.val]'hRel.clock_inv.owed_start_lt)) = ok rq) :
    ∃ s'' es, (tcpTakes mem).LayerInst.unsent s now f = ok s'' ∧
      TcpTopRel mem laws config key cookieKey deviceMtu s'' (l ++ es) (h ++ [.down (.request rq), .unsent f]) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  let s1 := stepped s now
  have hs1_ow : s1.owed = s.owed := by unfold s1 stepped; split <;> rfl
  have hs1_os : s1.owed_start = s.owed_start := by unfold s1 stepped; split <;> rfl
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 stepped; split <;> rfl
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by unfold s1 stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by unfold s1 stepped; split <;> rfl
  have hs1_prep : s1.prepared = Prepared.Reset := by unfold s1 stepped; split <;> exact hp
  have hs1_pop : popDeferredAt s1 = popDeferredAt s := by unfold popDeferredAt; rw [hs1_dm, hs1_da]
  have hstart1 : s1.owed_start.val < ((owedLaw laws).view s1.owed).length := by
    rw [hs1_ow, hs1_os]; exact hci.owed_start_lt
  have hlen1 : s1.owed_len.val ≤ ((owedLaw laws).view s1.owed).length := by
    rw [hs1_ow, hs1_ol]; exact hci.owed_len_le
  have hpos1 : 0 < s1.owed_len.val := by rw [hs1_ol]; exact hpos
  obtain ⟨_, a, d, htake, _, hav, hdv, halt⟩ := take_owed_exact (mem := mem) (laws := laws) s1 hstart1 hlen1 hpos1
  rw [hs1_os, hs1_ow] at hav
  rw [hs1_ol] at hdv
  rw [hs1_ow] at halt
  set o := ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt
  let s'' : Tcp M Bf Rn Rw Ow :=
    { s1 with
      owed_start := a, owed_len := d,
      deferred_mask := s.deferred_mask &&& ~~~DEFERRED_OWED,
      deferred_at := popDeferredAt s,
      prepared := Prepared.Nothing }
  have hunsent : (tcpTakes mem).LayerInst.unsent s now f = ok s'' := by
    have notRow : ∀ r, s.prepared ≠ .Row r := fun r hr => by
      have e : (stepped s now).prepared = s.prepared := by unfold stepped; split <;> rfl
      have h2 : (stepped s now).prepared = Prepared.Reset := hs1_prep
      rw [e, hr] at h2; cases h2
    change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s now f = ok s''
    rw [TcpEffect.Tcp.layer_unsent_not_row mem s now f notRow]
    simp only [TcpEffect.Tcp.unsent_chosen_eq]
    rw [step_clock_eq, bind_ok]
    have hsp' : (stepped s now).prepared = Prepared.Reset := hs1_prep
    simp only [uncurry_apply_pair, hsp']
    rw [htake, bind_ok]
    simp only [uncurry_apply_pair, hs1_dm, hs1_pop, s'']
  obtain ⟨ost, host_eq, host_len, host_rep, -⟩ := hq.owed_match
  have hrep_ne : ost.replies ≠ [] := by intro h0; rw [h0] at host_len; simp at host_len; omega
  rcases List.exists_cons_of_ne_nil hrep_ne with ⟨entry, rest, hrep_eq⟩
  obtain ⟨item0, ent0, hitem0, hent0, hmatch⟩ := host_rep 0 hpos
  have hidx0 : (s.owed_start.val + 0) % ((owedLaw laws).view s.owed).length = s.owed_start.val := by
    rw [Nat.add_zero, Nat.mod_eq_of_lt hci.owed_start_lt]
  rw [hidx0, List.getElem?_eq_getElem hci.owed_start_lt] at hitem0
  obtain rfl := Option.some.inj hitem0
  rw [hrep_eq] at hent0
  obtain rfl := Option.some.inj hent0
  have hlen_u_le : (TcpEffect.wireLen o).val ≤ 4294967295 :=
    Nat.le_trans (wireLen_le o) (by decide)
  obtain ⟨hrq_src, hrq_dst, hrq_proto, hrq_tos, hrq_hop, hrq_df, hrq_pay⟩ :=
    send_of_owed_fields o _ hlen_u_le rq hrq
  have hrq_pay' : rq.payload.val = (TcpEffect.wireLen o).val := hrq_pay
  have hclk_le : s.clock.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_right _ _
  obtain ⟨prs, hprs, -⟩ := hq.pending_reports_match
  cases entry with
  | reply arr seg bs =>
    have ha_dst := hmatch.destination
    have ha_src := hmatch.source
    have hseg_dt := hmatch.payload
    have hseg_op := hmatch.options
    have hbs_eq := hmatch.bytes
    have hbs_len : bs.length = (TcpEffect.wireLen o).val := hmatch.reply_bytes_length
    let ev : CallsEv Msg := .unsentReply (effNow s now).val arr seg bs (tcpRefusalOf f)
    have hstep : HostCalls.owedStep ost ev = some { ost with replies := rest } := by
      simp [HostCalls.owedStep, ev, hrep_eq]
    have hnd : NonDecreasing (l ++ [ev]) :=
      nonDecreasing_append_singleton hci.non_decreasing
        (fun e he ta hta => le_trans (calls_time_le_clock hci e he ta hta) hclk_le) rfl
    have hKept' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ [ev])
        (h ++ [.down (.request rq), .unsent f]) :=
      kept_append_down_unsent hRel.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
        (by
          simp only [tcpReading]
          exact ⟨hrq_src.trans ha_dst.symm, hrq_dst.trans ha_src.symm, hrq_proto,
            hrq_pay'.trans hbs_len.symm⟩)
        ⟨{ ost with replies := rest }, by unfold owedState at host_eq ⊢; rw [owedFrom_append, host_eq]; simp [owedFrom, hstep]⟩
        ⟨prs, by unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl⟩
        hnd fun _ _ => sizeRefusalOk_of_quiet rfl
    obtain ⟨hRel'', hAt, hOn⟩ := pop_owed_rel_core (mem := mem) (laws := laws) (config := config) (key := key)
      now a d ev ost (.reply arr seg bs) rest hRel hpos hav hdv halt host_eq hrep_eq hstep
      rfl (by simp [toHostLog, ev]) (fun _ => rfl) hKept'
      (recoverable_back_of_equiv_own (ev' := .sendReply (effNow s now).val arr seg bs)
        ⟨rfl, rfl⟩ rfl rfl (by rw [← hci.clock_eq]; exact hclk_le) rfl
        (fun st _ => by cases hrep : st.replies with | nil => rfl | cons x xs => cases x <;> rfl)
        (fun _ => rfl) (fun _ _ => ⟨(by intro h; dsimp [ev] at h; cases h), (by intro h; cases h)⟩))
    exact ⟨s'', [ev], hunsent, hRel'', hAt, hOn⟩
  | conn src' dst' tx more =>
    have hsrc' := hmatch.source
    have hdst' := hmatch.destination
    have hds := hmatch.diffserv
    have htl := hmatch.ttl
    have hseg_dt := hmatch.payload
    have hseg_op := OwedConnMatches.options_owed hmatch
    have hbs_eq := hmatch.bytes
    have hdf := hmatch.dont_fragment
    have hect := hmatch.ect
    have hbs_len : tx.bytes.length = (TcpEffect.wireLen o).val := hmatch.conn_bytes_length
    let ev : CallsEv Msg := .unsentConnReply (effNow s now).val src' dst' tx more (tcpRefusalOf f)
    have hstep : HostCalls.owedStep ost ev = some { ost with replies := rest } := by
      simp [HostCalls.owedStep, ev, hrep_eq]
    have hnd : NonDecreasing (l ++ [ev]) :=
      nonDecreasing_append_singleton hci.non_decreasing
        (fun e he ta hta => le_trans (calls_time_le_clock hci e he ta hta) hclk_le) rfl
    have hKept' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ [ev])
        (h ++ [.down (.request rq), .unsent f]) :=
      kept_append_down_unsent hRel.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
        (by
          simp only [tcpReading]
          exact ⟨hrq_src.trans hsrc'.symm, hrq_dst.trans hdst'.symm, hrq_proto,
            by simpa [hdf] using hrq_df, by rw [hrq_tos]; exact hds,
            fun v hv => htl v (by rw [← hrq_hop]; exact hv),
            by rw [hrq_tos]; exact hect.symm, hrq_pay'.trans hbs_len.symm⟩)
        ⟨{ ost with replies := rest }, by unfold owedState at host_eq ⊢; rw [owedFrom_append, host_eq]; simp [owedFrom, hstep]⟩
        ⟨prs, by unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl⟩
        hnd fun _ _ => sizeRefusalOk_of_quiet rfl
    obtain ⟨hRel'', hAt, hOn⟩ := pop_owed_rel_core (mem := mem) (laws := laws) (config := config) (key := key)
      now a d ev ost (.conn src' dst' tx more) rest hRel hpos hav hdv halt host_eq hrep_eq hstep
      rfl (by simp [toHostLog, ev]) (fun _ => rfl) hKept'
      (recoverable_back_of_equiv_own (ev' := .sendConnReply (effNow s now).val src' dst' tx more)
        ⟨rfl, rfl⟩ rfl rfl (by rw [← hci.clock_eq]; exact hclk_le) rfl
        (fun st _ => by cases hrep : st.replies with | nil => rfl | cons x xs => cases x <;> rfl)
        (fun _ => rfl) (fun _ _ => ⟨(by intro h; dsimp [ev] at h; cases h), (by intro h; cases h)⟩))
    exact ⟨s'', [ev], hunsent, hRel'', hAt, hOn⟩

#print axioms deferred_reset_rel
#print axioms emit_reset_rel
#print axioms unsent_reset_rel

end EmitUnsentReset
end TcpLayerTopTimersReset
