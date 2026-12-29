import DatagramsInterface.Effect.TooBig
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.ActiveSlot
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.HardReads.PassiveHardIcmpListenReadback
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.HardReads.PassiveHardIcmpListenSlotInv
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Opening
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Effect
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Retry
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Report
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Shapes
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.TooBig.Answer
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Helpers
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.MatchedQuiet
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Quoted
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.ReportOn
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Icmp.NoMatch
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Errored
import TcpLayer.Lemmas.Handshake.Icmp.Specs.FlightAbort.IcmpOpeningHardActiveResult
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.CongestionLeSmssCap
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.PathMtuSpec
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Reading
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Upsert
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.Specs.StepNoopEvent
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Log
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Icmp.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.Report
import TcpLayer.Effect.Tcp.ArriveReady
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopJoin
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopHandshakeArriveIcmp
open TcpLayerTopRecoverable
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpEnd

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj)

/-! # TcpLayerTopHandshakeArriveIcmpEnd: arrive_icmp_records and arrive_icmp_plus -/

variable {M Bf Rn Rw Ow : Type}

theorem arrive_icmp_records {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (hreadsW : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnbW : NotBeforeInv deviceMtu mem laws s cs l) (hdueW : DueInv deviceMtu mem laws s cs l)
    (hrec : TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s cs) :
    IcmpArrivalRecords mem laws config key cookieKey deviceMtu s cs l h now (.Upward (.Error p e)) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have harr_of : ∀ s', Tcp.report mem s1 e = ok s' →
      Tcp.arrive_ready mem s now (.Upward (.Error p e)) = ok (.Done, s') := fun s' hrep => by
    simp only [tcpTakes,
      TcpEffect.Tcp.arrive_ready_eq, TcpEffect.Tcp.arrive_slow_eq,
      hclk, bind_ok, uncurry_apply_pair, s1]
    rw [hrep, bind_ok]
  have hnoop : Tcp.report mem s1 e = ok { s1 with too_big := none } →
      ((tcpErroredOf e).protocol = 6 →
        ∀ pair, icmpQuotedPair (tcpErroredOf e) = some pair →
          ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
            pair ∉ (held cs (toHostLog l)).tcbs) →
      IcmpArrivalRecords mem laws config key cookieKey deviceMtu s cs l h now
        (.Upward (.Error p e)) := by
    intro hrep unmatched
    let s1' : Tcp M Bf Rn Rw Ow := { s1 with too_big := none }
    have harr := harr_of s1' hrep
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let ev : CallsEv Msg := .unmatchedIcmp t (tcpErroredOf e)
    obtain ⟨hRel', hAt, hOT, hr', hrows', hnb', hdue'⟩ := step_noop_event_with (xs := [.below (.Upward (.Error p e))])
      now eff ev hRel heff
      rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ h0 => by simp [ev] at h0)
      (append_unmatched_tcp_error _ _ hRel.kept.allowed.2.2.2.2.1 unmatched)
      (by simp [ev, CallsEv.below, tookBelow, tcpReading])
      (by simp [ev, CallsEv.above, tookAbove])
      (by simp [ev, CallsEv.up, ups])
      (by simp [ev, CallsEv.down, downs]) hreadsW hrows hnbW hdueW
    refine IcmpArrivalRecords.of_native harr (fun _ => .of_rows rfl) ?_
    exact TcpLayerTopRowsInvPlus.arriveOblRecords_of_rowsKept
      ⟨.Done, s1', harr, trivial, Or.inl ⟨[ev], ⟨hRel'.with_too_big none, rfl, hr', hrows'.with_too_big none, hnb'.with_too_big none, hdue'.with_too_big none⟩, hAt, hOT, (fun h0 => by cases h0),
        (fun _ h0 => by cases h0)⟩⟩
  by_cases hpr : e.protocol != 6#u8
  · refine hnoop (by simp only [TcpEffect.Tcp.report_eq]; simp only [hpr, ↓reduceIte]) ?_
    intro hproto
    have hsix : e.protocol = 6#u8 := UScalar.eq_of_val_eq (by simpa [tcpErroredOf] using hproto)
    simp [hsix] at hpr
  · have hpr6 : e.protocol = 6#u8 := UScalar.eq_of_val_eq (by simp at hpr; exact hpr)
    have hproto6 : (tcpErroredOf e).protocol = 6 := by simp [tcpErroredOf, hpr6]
    obtain ⟨bs, hbs, hbs_shape, hbs_read, hbs_bounds⟩ := errored_bytes_spec e
    by_cases hlen2 : Slice.len bs < 2#usize
    · refine hnoop (by simp only [TcpEffect.Tcp.report_eq]; simp only [hpr, Bool.false_eq_true, ↓reduceIte, hbs, bind_ok, hlen2]) ?_
      intro _ _ pair
      have hlt : (Slice.len bs).val < 2 := hlen2
      have hshort : ¬ 2 ≤ (tcpErroredOf e).messageLength := by
        rw [← hbs_read]
        simpa [Slice.len_val, Slice.length] using hlt
      simp [icmpQuotedPair, hshort] at pair
    · have hbs_ge2 : 2 ≤ bs.val.length := by
        have : ¬ (Slice.len bs).val < (2#usize).val := hlen2
        rw [Slice.len_val, Slice.length] at this; simp at this; omega
      obtain ⟨quoted, hquoted, hq_val⟩ := errored_quoted_spec e
      by_cases hlen8 : Slice.len quoted < 8#usize
      · have hshort : (tcpErroredOf e).quoted.length < 8 := by
          obtain ⟨quote, hquote, hquote_read⟩ := errored_quoted_readback e
          have heq := ok_inj (hquote.symm.trans hquoted)
          rw [heq] at hquote_read
          rw [← hquote_read]
          have hlt : (Slice.len quoted).val < 8 := hlen8
          simpa [Slice.len_val, Slice.length, tcpOcts] using hlt
        have report := fun s' => report_discards_incomplete_tcp_quote mem s' e hshort
        refine IcmpArrivalRecords.of_native (harr_of _ (report s1).1) (fun _ => .of_rows rfl) ?_
        refine TcpLayerTopRowsInvPlus.arriveOblRecords_of_rowsKept
          (arrive_icmp_unmatched_with now p e hRel ?_ (fun _ => (report _).1) hreadsW hrows hnbW hdueW)
        apply append_unmatched_tcp_error _ _ hRel.kept.allowed.2.2.2.2.1
        intro _ _ pair
        rw [(report s).2] at pair
        cases pair
      · have hq_ge8 : 8 ≤ quoted.val.length := by
          have : ¬ (Slice.len quoted).val < (8#usize).val := hlen8
          rw [Slice.len_val, Slice.length] at this; simp at this; omega
        obtain ⟨net, hnet, hnetE⟩ : ∃ net, transport_network e.quoted_endpoints = ok net ∧
            net = TcpEffect.endpointsNetwork e.quoted_endpoints :=
          ⟨_, TcpEffect.transport_network_eq _, rfl⟩
        have hv6_res := errored_ipv6_spec e
        let v6 : Bool := (tcpErroredOf e).ipv6
        let b : Bool := quotedNetworkIpv6 net
        by_cases hv6b : v6 != b
        · refine hnoop (by
            simp only [TcpEffect.Tcp.report_eq]
            clear hnetE
            cases net <;>
              simp only [v6, b, quotedNetworkIpv6, hpr, Bool.false_eq_true, ↓reduceIte, hbs, bind_ok,
                hlen2, hquoted, hlen8, hnet, hv6_res, uncurry_apply_pair] at hv6b ⊢
            all_goals rw [ite_eq_left hv6b]) ?_
          intro _ _ pair
          rw [icmp_quoted_pair_none e v6 rfl (Or.inl (by rw [← hnetE]; simpa using hv6b))] at pair
          cases pair
        · have hv6_eq_b : v6 = b := by simpa using hv6b
          by_cases hmal : ((¬ v6) && (((e.quoted_header_len &&& 3#u16) != 0#u16 ||
              e.quoted_header_len < 20#u16) || e.quoted_header_len > 60#u16)) = true
          · refine hnoop (by
              simp only [TcpEffect.Tcp.report_eq]
              clear hnetE
              cases net <;>
                simp only [v6, b, quotedNetworkIpv6, hpr, Bool.false_eq_true, ↓reduceIte, hbs, bind_ok,
                  hlen2, hquoted, hlen8, hnet, hv6_res, uncurry_apply_pair] at hv6b ⊢
              all_goals simp only [hv6b, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
              all_goals rw [ite_eq_left hmal]) ?_
            intro _ _ pair
            obtain ⟨hv4, notWell⟩ := (malformed_header_iff v6 e.quoted_header_len).mp hmal
            rw [icmp_quoted_pair_none e v6 rfl (Or.inr ⟨hv4, notWell⟩)] at pair
            cases pair
          · have hmal' : ((¬ v6) && (((e.quoted_header_len &&& 3#u16) != 0#u16 ||
                e.quoted_header_len < 20#u16) || e.quoted_header_len > 60#u16)) = false :=
              Bool.eq_false_iff.mpr hmal
            have hwell : v6 = false → ipv4HeaderLengthOk e.quoted_header_len.val = true := fun hv4 =>
              Bool.eq_true_of_ne_false fun bad => hmal ((malformed_header_iff v6 _).mpr ⟨hv4, bad⟩)
            let qtl : U16 := if v6 then 0#u16 else e.quoted_ip_len
            let qihl : U16 := if v6 then 0#u16 else e.quoted_header_len
            have hqt_eq : (if v6 then ok (0#u16, 0#u16) else ok (e.quoted_ip_len, e.quoted_header_len) :
                Result (U16 × U16)) = ok (qtl, qihl) := by
              dsimp only [qtl, qihl]; cases v6 <;> rfl
            have quotedPathHeader : v6 = false →
                qtl.val = (tcpErroredOf e).quotedTotalLength ∧
                qihl.val = (tcpErroredOf e).quotedHeaderLength ∧
                (tcpErroredOf e).quotedHeaderLength ≤ 60 := by
              intro hv4
              have well := hwell hv4
              simp only [ipv4HeaderLengthOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at well
              dsimp only [qtl, qihl]; rw [hv4]
              exact ⟨rfl, rfl, well.2⟩
            obtain ⟨b0, hb0, hv0⟩ := ok_of_spec (Slice.index_usize_spec quoted 0#usize (by simp [Slice.length]; omega))
            obtain ⟨b1, hb1, hv1⟩ := ok_of_spec (Slice.index_usize_spec quoted 1#usize (by simp [Slice.length]; omega))
            obtain ⟨b2, hb2, hv2⟩ := ok_of_spec (Slice.index_usize_spec quoted 2#usize (by simp [Slice.length]; omega))
            obtain ⟨b3, hb3, hv3⟩ := ok_of_spec (Slice.index_usize_spec quoted 3#usize (by simp [Slice.length]; omega))
            obtain ⟨b4, hb4, hv4⟩ := ok_of_spec (Slice.index_usize_spec quoted 4#usize (by simp [Slice.length]; omega))
            obtain ⟨b5, hb5, hv5⟩ := ok_of_spec (Slice.index_usize_spec quoted 5#usize (by simp [Slice.length]; omega))
            obtain ⟨b6, hb6, hv6_⟩ := ok_of_spec (Slice.index_usize_spec quoted 6#usize (by simp [Slice.length]; omega))
            obtain ⟨b7, hb7, hv7⟩ := ok_of_spec (Slice.index_usize_spec quoted 7#usize (by simp [Slice.length]; omega))
            obtain ⟨i7, hi7_eq, hi7_val⟩ := quoted_be16_val b0 b1
            obtain ⟨i13, hi13_eq, hi13_val⟩ := quoted_be16_val b2 b3
            obtain ⟨qseq, hqseq_eq, hqseq_val⟩ := quoted_be32_val b4 b5 b6 b7
            let ends : conn.Ends := { network := net, local_port := i7, remote_port := i13 }
            obtain ⟨cnt, hcnt, _⟩ := hrows.count_ok
            obtain ⟨o2, hconn, hconn_some, hnone⟩ := connection_spec laws.rows s1 cnt hcnt ends
            have hconn' : Tcp.connection mem { s1 with too_big := none } ends = ok o2 := by
              simpa only [TcpEffect.Tcp.connection_eq] using hconn
            have hrep_prefix : Tcp.report mem s1 e =
                (match o2 with
                | none => ok { s1 with too_big := none }
                | some at_ => do
                  let message ← fictionet_interface_datagrams.ErroredSharedASliceU8.message e
                  let (o3, row_mut_back) ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows at_
                  match o3 with
                  | none => ok { s1 with rows := row_mut_back none, too_big := none }
                  | some row => do
                    let b1 ← fictionet_interface_datagrams.IcmpMessage.too_big message v6
                    let b2 ← icmp.Conn.sent_unacknowledged
                      mem.coreconvertAsRefSelf_BufferSliceU8Inst
                      mem.coreconvertAsMutSelf_BufferSliceU8Inst
                      mem.coreconvertAsRefSelf_RunsSliceRunInst
                      mem.coreconvertAsMutSelf_RunsSliceRunInst
                      row qseq
                    let o4 ← if b1 && b2 then fictionet_interface_datagrams.ErroredSharedASliceU8.too_big e else ok none
                    let (effect, row1) ← icmp.Conn.icmp_error_with_quote
                      mem.coreconvertAsRefSelf_BufferSliceU8Inst
                      mem.coreconvertAsMutSelf_BufferSliceU8Inst
                      mem.coreconvertAsRefSelf_RunsSliceRunInst
                      mem.coreconvertAsMutSelf_RunsSliceRunInst
                      row message v6 qseq qtl qihl
                    let abort ← match effect with | .Kept => ok false | .Advise => ok false | .Abort => ok true
                    let row2 ←
                      if abort then
                        icmp.Conn.hard_icmp_close
                          mem.coreconvertAsRefSelf_BufferSliceU8Inst
                          mem.coreconvertAsMutSelf_BufferSliceU8Inst
                          mem.coreconvertAsRefSelf_RunsSliceRunInst
                          mem.coreconvertAsMutSelf_RunsSliceRunInst
                          row1
                      else ok row1
                    let owed ← if row2.reports.pending then ok true else ok s1.reports_owed
                    let advise ← match effect with | .Kept => ok false | .Advise => ok true | .Abort => ok false
                    if advise then
                      ok { s1 with rows := row_mut_back (some row2), reports_owed := owed, advice_owed := true, too_big := o4 }
                    else ok { s1 with rows := row_mut_back (some row2), reports_owed := owed, too_big := o4 }) := by
              simp only [TcpEffect.Tcp.report_eq]
              simp only [lift, bind_ok] at hi7_eq hi13_eq hqseq_eq
              obtain ⟨v1, h1, hi7_eq⟩ := TcpLayerScoreboard.bind_ok_inv hi7_eq
              obtain rfl := ok_inj hi7_eq
              obtain ⟨v2, h2, hi13_eq⟩ := TcpLayerScoreboard.bind_ok_inv hi13_eq
              obtain rfl := ok_inj hi13_eq
              obtain ⟨v3, h3, hqseq_eq⟩ := TcpLayerScoreboard.bind_ok_inv hqseq_eq
              obtain ⟨v4', h4, hqseq_eq⟩ := TcpLayerScoreboard.bind_ok_inv hqseq_eq
              obtain ⟨v5, h5, hqseq_eq⟩ := TcpLayerScoreboard.bind_ok_inv hqseq_eq
              obtain rfl := ok_inj hqseq_eq
              clear hnetE
              simp only [v6, qtl, qihl] at hmal' hqt_eq
              cases net <;>
              · simp only [v6, b, quotedNetworkIpv6, ends, hpr, Bool.false_eq_true, ↓reduceIte, hbs,
                  bind_ok, hlen2, hquoted, hlen8, hnet, hv6_res, uncurry_apply_pair] at hv6b hconn' ⊢
                simp only [hv6b, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, hmal', hqt_eq,
                  uncurry_apply_pair, hb0, h1, hb1, hb2, h2, hb3, hb4, h3, hb5, h4, hb6, h5, hb7, hconn']
                cases o2 <;> rfl
            have hcontrol : 2 ≤ (tcpErroredOf e).messageLength := hbs_read ▸ hbs_ge2
            obtain ⟨hqpair, hqseq_spec⟩ := icmp_quoted_pair_and_seq e quoted net v6 i7 i13 qseq
              hcontrol hq_ge8 hq_val hnetE rfl hv6_eq_b hwell
              (by rw [hi7_val, hv0, hv1]; rfl) (by rw [hi13_val, hv2, hv3]; rfl)
              (by rw [hqseq_val, hv4, hv5, hv6_, hv7]; rfl)
            cases o2 with
            | none =>
              exact hnoop hrep_prefix (fun _ pair hq cs hr => by rw [hqpair] at hq; cases hq; exact TcpLayerTopHandshakeIcmpNoMatch.icmp_unmatched_of_no_connection hRel hRel.opened.first (fun j r hs => hnone rfl j r hs) cs hr)
            | some at_ =>
              dsimp only at hrep_prefix
              obtain ⟨row, hslot1, hft, hends_eq⟩ := hconn_some at_ rfl
              have hslot : SlotSome mem s at_ row := hslot1
              have sentSyn : row.send.una.val < row.send.max.val →
                  row.state = .SynSent → row.send.max ≠ row.send.iss := by
                intro inFlight state maxEq
                have unaEq := (hrows.syn_una_iss_sync at_ row hslot hft).1 (Or.inl state)
                rw [unaEq, maxEq] at inFlight
                exact (Nat.lt_irrefl _ inFlight).elim
              obtain ⟨msg, hmsg, hkind_eq, hcode_eq⟩ := errored_message_spec e
              have hqpair_row : icmpQuotedPair (tcpErroredOf e) = some (endsToPair row.ends) := by
                rw [hends_eq]; exact hqpair
              have ⟨n_cnt, hcnt', hat_lt, hrow_at⟩ := hslot
              obtain ⟨o3, row_mut_back, ho3_eq, hrmut⟩ := laws.rows.1 s.rows at_
              have ho3_some : o3 = some row := ok_inj (ho3_eq.symm.trans hrow_at)
              subst ho3_some
              have hback_of : ∀ r_new : conn.Conn Bf Rn,
                  mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (row_mut_back (some r_new)) =
                    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
                  ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (row_mut_back (some r_new)) j =
                    if j = at_ then ok (some r_new) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j :=
                fun r_new => laws.rows.2.1 s.rows at_ row row_mut_back hrmut r_new
              have clearWrite (selected : conn.Conn Bf Rn) {after : Tcp M Bf Rn Rw Ow}
                  (written : after.rows = row_mut_back (some selected))
                  (stable : selected.incarnation.state ≠ .Closed →
                    selected.incarnation.wait_v6 = row.incarnation.wait_v6)
                  (events : List (CallsEv Msg)) : ClearsWaits mem s after events := by
                obtain ⟨count, rows⟩ := hback_of selected
                have last : SlotSome mem after at_ selected :=
                  ⟨n_cnt, (by rw [written]; exact count.trans hcnt'), hat_lt, by rw [written, rows, ite_eq_left rfl]⟩
                exact .of_slot hslot last (fun j other => by rw [written, rows, ite_eq_right other])
                  fun _ live changed => (changed (stable live)).elim
              have hwf_i := hrows.slot_wf at_ row hslot
              have hf_i := hwf_i.connected hft
              have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
              have huna_lt : row.send.una.val < 2 ^ 62 := by
                have := hf_i.una_le_next; have := hf_i.next_le_max; have := hf_i.max_lt_limit; omega
              obtain ⟨said, eff_i, row1, hreading, hicmp, hcases⟩ := icmp_error_with_quote_spec
                mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst
                row msg v6 qseq qtl qihl huna_lt hwf_i.flight.bounds hf_i.max_lt_limit
              let pos_tb := TcpEffect.liftSeq row.incarnation.send.una qseq
              have hsu : icmp.Conn.sent_unacknowledged
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst
                  row qseq = ok ((pos_tb >= row.incarnation.send.una) && (pos_tb < row.incarnation.send.max)) := by
                rw [TcpEffect.sent_unacknowledged_eq, TcpEffect.lift_seq_eq, bind_ok]
              obtain ⟨tb_full, htb_full⟩ := DatagramsEffect.errored_too_big_total e
              let tb : Option fictionet_interface_datagrams.TooBig :=
                if DatagramsEffect.isTooBigMessage msg v6 && ((pos_tb >= row.incarnation.send.una) && (pos_tb < row.incarnation.send.max))
                then tb_full else none
              have htb_step : (if DatagramsEffect.isTooBigMessage msg v6 && ((pos_tb >= row.incarnation.send.una) && (pos_tb < row.incarnation.send.max))
                  then fictionet_interface_datagrams.ErroredSharedASliceU8.too_big e else ok none) = ok tb := by
                dsimp only [tb]
                split
                · exact htb_full
                · rfl
              rw [hmsg, bind_ok, show s1.rows = s.rows from rfl, hrmut, bind_ok] at hrep_prefix
              simp only [uncurry_apply_pair, DatagramsEffect.icmp_message_too_big_eq, bind_ok,
                hsu, htb_step, hicmp] at hrep_prefix
              rcases hcases with ⟨heffect, hrow1, hignored⟩ | hcases
              · simp only [heffect, hrow1, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hrep_prefix
                let s' : Tcp M Bf Rn Rw Ow :=
                  if row.reports.pending then { s1 with rows := row_mut_back (some row), reports_owed := true, too_big := tb }
                  else { s1 with rows := row_mut_back (some row), too_big := tb }
                have hrep_ok : Tcp.report mem s1 e = ok s' := by
                  dsimp only [s']; cases hp : row.reports.pending <;> simpa only [hp, bind_ok, Bool.false_eq_true, ↓reduceIte] using hrep_prefix
                refine IcmpArrivalRecords.of_native (harr_of s' hrep_ok)
                  (clearWrite row (by dsimp [s']; split <;> rfl) (fun _ => rfl)) ?_
                refine arrive_icmp_matched_quiet
                    (hs'_gen := by dsimp only [s']; split <;> rfl)
                    (hs'_ck := by dsimp only [s']; split <;> rfl) (hs'_am := by dsimp only [s']; split <;> rfl) (hs'_dev := by dsimp only [s']; split <;> rfl)
                    now eff p e at_ row msg v6 row.changed row.soft_error
                  hRel hreadsW hrows hnbW hdueW heff (harr_of s' hrep_ok) hslot hft hproto6 hqpair_row rfl hkind_eq hcode_eq hreading ?_ ?_
                · rcases hignored with hquench | ⟨pos, hlift, houtside⟩
                  · exact Or.inl ⟨hquench, rfl, rfl⟩
                  · exact Or.inr (Or.inl ⟨qseq, pos, hqseq_spec, hlift, houtside, rfl, rfl⟩)
                · have rowFrame : ({ row with changed := row.changed, incarnation.soft_error := row.soft_error } :
                      conn.Conn Bf Rn) = row := by cases row; rfl
                  refine ⟨by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl,
                    by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl,
                    by dsimp [s']; split <;> rfl, by dsimp [s']; split; exact Or.inl rfl; exact Or.inr rfl,
                    by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl,
                    by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> exact (hback_of row).1, fun j => ?_⟩
                  rw [rowFrame]
                  dsimp [s']; split <;> exact (hback_of row).2 j
              · rcases hcases with ⟨pos, hlift, huna_le, hpos_lt, hcases⟩
                by_cases ordinary : said = .Hard ∨ said = .Soft
                · have disposition : (eff_i, row1) = TcpEffect.icmpDisposition row msg v6 said := by
                    rcases ordinary with hs | hs <;> simpa only [hs] using hcases
                  by_cases opensHard : said = .Hard ∧ (row.state = .SynSent ∨ row.state = .SynReceived)
                  · have hardReading : icmp.reading msg v6 = ok .Hard := opensHard.1 ▸ hreading
                    have openState := opensHard.2
                    by_cases back : TcpLayerReturnsToListen.returnsToListen row = false
                    · have reset := hrows.live_no_reset at_ row hslot (by
                        rcases openState with state | state <;> rw [state] <;> intro impossible <;> cases impossible)
                      obtain ⟨rs, mask, nativeReport, nativeClose, _, sound, deferred⟩ :=
                        icmp_opening_hard_active_result
                          mem.coreconvertAsRefSelf_BufferSliceU8Inst
                          mem.coreconvertAsMutSelf_BufferSliceU8Inst
                          mem.coreconvertAsRefSelf_RunsSliceRunInst
                          mem.coreconvertAsMutSelf_RunsSliceRunInst
                          row msg v6 qseq qtl qihl pos hardReading hlift ⟨huna_le, hpos_lt⟩
                          openState back reset
                      obtain ⟨abort, marked⟩ := Prod.mk.inj (ok_inj (hicmp.symm.trans nativeReport))
                      let closed : conn.Conn Bf Rn :=
                        { synSentAbortedRow (TcpEffect.icmpDisposition row msg v6 .Hard).2 rs with
                          incarnation.cold_mask := mask }
                      let writeback : Tcp M Bf Rn Rw Ow := { s1 with rows := row_mut_back (some closed), too_big := tb }
                      let final : Tcp M Bf Rn Rw Ow :=
                        if closed.reports.pending then { writeback with reports_owed := true } else writeback
                      have reportRun : Tcp.report mem s1 e = ok final := by
                        simp only [abort, marked, bind_ok, uncurry_apply_pair, ↓reduceIte,
                          Bool.false_eq_true, nativeClose.trans (rfl : _ = ok closed)] at hrep_prefix
                        rw [hrep_prefix]
                        cases pending : closed.reports.pending <;>
                          simp only [final, writeback, pending, bind_ok, Bool.false_eq_true, ↓reduceIte]
                      have write := hback_of closed
                      have update : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 final at_ closed := by
                        refine { clock := ?_, owed := ?_, owed_start := ?_, owed_len := ?_, key_eq := ?_,
                                 generation := ?_, cookies := ?_, cookie_ack_mtu := ?_, device_mtu := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_, count := ?_,
                                 other := ?_, at_row := ?_ }
                        all_goals dsimp [final, writeback]; split
                        all_goals first
                          | rfl
                          | exact write.1
                          | intro j different; simpa only [different, ↓reduceIte] using write.2 j
                          | simpa only [↓reduceIte] using write.2 at_
                      have reportFlag : s1.reports_owed = true → final.reports_owed = true := by
                        intro flag
                        dsimp [final, writeback]
                        split <;> first | rfl | exact flag
                      have adviceFlag : s1.advice_owed = true → final.advice_owed = true := by
                        intro flag
                        dsimp [final, writeback]
                        split <;> exact flag
                      have selectedReport : closed.reports.pending = true → final.reports_owed = true := by
                        intro pending
                        simp [final, writeback, pending]
                      have opening : (row.state = .SynSent ∧ row.send.iss.val < row.send.max.val) ∨
                          row.state = .SynReceived := by
                        rcases openState with sent | received
                        · have una := (hrows.syn_una_iss_sync at_ row hslot hft).1 (Or.inl sent)
                          refine Or.inl ⟨sent, ?_⟩
                          rw [← una]
                          exact Nat.lt_of_le_of_lt huna_le hpos_lt
                        · exact Or.inr received
                      apply arrive_icmp_clocked_report now eff p e hRel hreadsW hrows hnbW hdueW hclk heff
                        reportRun
                      dsimp only
                      intro clockedRel clockedReads clockedRows clockedTimers clockedDue
                      have clockedSlot : SlotSome mem s1 at_ row := hslot
                      obtain ⟨clockedInc, last, rowMatch, _⟩ :=
                        slot_tcb_inc clockedRows clockedSlot hft
                      have active : ActiveRowInc deviceMtu mem laws s1 cs _ at_ row clockedInc :=
                        ⟨clockedSlot, fun hclosed => by rw [hclosed] at hft; exact hft, last, rowMatch⟩
                      obtain ⟨relation, eventsAt, timely, records⟩ := active_hard_icmp_native_step (b := .Upward (.Error p e))
                        clockedRel clockedReads clockedRows clockedTimers clockedDue active opening back
                        update reportFlag adviceFlag selectedReport msg v6 (tcpErroredOf e)
                        hardReading rfl hkind_eq.symm hcode_eq.symm hproto6 hqpair_row qseq pos hqseq_spec
                        hlift ⟨huna_le, hpos_lt⟩ rfl rs mask rfl sound deferred
                      have atClock : s1.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
                        change eff.val = max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l)
                        rw [heff, hRel.clock_inv.clock_eq, Nat.max_comm]
                      exact ⟨_, relation, atClock ▸ eventsAt, atClock ▸ timely, records,
                        clearWrite closed (by dsimp [final]; split <;> rfl) (fun live => (live rfl).elim) _⟩
                    · obtain ⟨passive, noFin⟩ := (TcpLayerReturnsToListen.returnsToListen_iff row).mp
                        (by simpa using back)
                      obtain ⟨oldInc, _, oldMatch, _⟩ := slot_tcb_inc hrows hslot hft
                      have received : row.state = .SynReceived := by
                        rcases openState with sent | received
                        · have active := syn_sent_opened_active oldMatch sent
                          cases active.symm.trans passive
                        · exact received
                      obtain ⟨rs, mask, nativeReport, _, clean, saved, nativeClose, sound, deferred⟩ :=
                        icmp_opening_hard_passive_result
                          mem.coreconvertAsRefSelf_BufferSliceU8Inst
                          mem.coreconvertAsMutSelf_BufferSliceU8Inst
                          mem.coreconvertAsRefSelf_RunsSliceRunInst
                          mem.coreconvertAsMutSelf_RunsSliceRunInst
                          row msg v6 qseq qtl qihl pos hardReading hlift ⟨huna_le, hpos_lt⟩
                          received ((TcpLayerReturnsToListen.returnsToListen_iff row).mpr
                            ⟨passive, noFin⟩)
                      obtain ⟨abort, marked⟩ := Prod.mk.inj (ok_inj (hicmp.symm.trans nativeReport))
                      let noted := (TcpEffect.icmpDisposition row msg v6 .Hard).2
                      let listener : conn.Conn Bf Rn :=
                        { TcpLayerTopHandshakeSynRecvEndNextListen.listenRow noted rs with
                          reports := TcpLayerPassiveBackToListen.abandonedReports noted.reports
                            (UScalar.cast .U64 noted.send_buffer.len),
                          incarnation.cold_mask := mask }
                      let writeback : Tcp M Bf Rn Rw Ow :=
                        { s1 with rows := row_mut_back (some listener), too_big := tb }
                      have reportRun : Tcp.report mem s1 e = ok
                          (if listener.reports.pending then { writeback with reports_owed := true }
                            else writeback) := by
                        simp only [abort, marked, bind_ok, uncurry_apply_pair, ↓reduceIte,
                          Bool.false_eq_true, nativeClose.trans (rfl : _ = ok listener)] at hrep_prefix
                        rw [hrep_prefix]
                        cases pending : listener.reports.pending <;>
                          simp only [writeback, pending, bind_ok, Bool.false_eq_true, ↓reduceIte]
                      have finish (after : conn.Conn Bf Rn)
                          (written : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 writeback at_ after)
                          (flags : writeback.reports_owed = s1.reports_owed ∧
                            writeback.advice_owed = s1.advice_owed)
                          (frame : after.generation = row.generation ∧ after.ends = row.ends ∧
                            after.bound = row.bound ∧ after.reset = row.reset ∧
                            (after.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
                            after.reports = listener.reports ∧
                            after.retrans.negative_advice_owed = row.retrans.negative_advice_owed)
                          (listening : after.state = .Listen)
                          (shape : after = listener) :
                          IcmpArrivalRecords mem laws config key cookieKey deviceMtu s cs l h now
                            (.Upward (.Error p e)) := by
                        let final := if listener.reports.pending then { writeback with reports_owed := true }
                          else writeback
                        obtain ⟨generation, ends, bound, reset, afterDeferred, afterReports, advice⟩ := frame
                        have update : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 final at_ after := by
                          refine { clock := ?_, owed := ?_, owed_start := ?_, owed_len := ?_, key_eq := ?_,
                                   generation := ?_, cookies := ?_, cookie_ack_mtu := ?_, device_mtu := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_, count := ?_,
                                   other := ?_, at_row := ?_ }
                          all_goals dsimp [final]; split
                          all_goals first
                            | exact written.clock | exact written.owed | exact written.owed_start
                            | exact written.owed_len | exact written.key_eq | exact written.generation | exact written.turn
                            | exact written.deferred_mask | exact written.deferred_at | exact written.cookies | exact written.cookie_ack_mtu | exact written.device_mtu
                            | exact written.count | exact written.other | exact written.at_row
                        have reportFlag : s1.reports_owed = true → final.reports_owed = true := by
                          intro owed
                          dsimp [final]
                          split <;> first | rfl | exact flags.1.trans owed
                        have adviceFlag : s1.advice_owed = true → final.advice_owed = true := by
                          intro owed
                          dsimp [final]
                          split <;> exact flags.2.trans owed
                        have noReport : final.reports_owed = false → after.reports.pending = false := by
                          intro off
                          rw [afterReports]
                          cases state : listener.reports.pending
                          · rfl
                          · simp [final, state] at off
                        apply arrive_icmp_clocked_report now eff p e hRel hreadsW hrows hnbW hdueW hclk heff
                          reportRun
                        dsimp only
                        intro clockedRel reads rows timers due
                        have clockedSlot : SlotSome mem s1 at_ row := hslot
                        obtain ⟨inc, last, matched, _⟩ := slot_tcb_inc rows clockedSlot hft
                        have active : ActiveRowInc deviceMtu mem laws s1 cs _ at_ row inc :=
                          ⟨clockedSlot, fun hclosed => by rw [hclosed] at hft; exact hft, last, matched⟩
                        have noAdvice : final.advice_owed = false → after.retrans.negative_advice_owed = false := by
                          intro off
                          have beforeOff : s1.advice_owed = false := by
                            cases old : s1.advice_owed
                            · rfl
                            · rw [off] at adviceFlag
                              cases adviceFlag old
                          rw [advice]
                          exact clockedRel.host_queue.advice_owed_sound beforeOff at_ row clockedSlot
                        have reports : after.reports =
                            TcpLayerPassiveBackToListen.abandonedReports
                              (TcpEffect.icmpDisposition row msg v6 .Hard).2.reports
                              (UScalar.cast .U64 row.send_buffer.len) :=
                          afterReports
                        obtain ⟨_, _, _, pendingBefore, _⟩ := clockedRel.host_queue.pending_reports_match
                        have guardIff : (UScalar.cast .U64 row.send_buffer.len > 0#u64) ↔
                            0 < row.send_buffer.len.val := by
                          change 0 < (UScalar.cast .U64 row.send_buffer.len).val ↔ _
                          rw [TcpLayerScoreboard.cast_usize_u64]
                        have pending : after.reports.pending = true ↔ rowPendingReports after ≠ [] := by
                          by_cases pos : 0 < row.send_buffer.len.val
                          · have added : after.reports =
                                { noted.reports with
                                  abandoned := core.num.U64.saturating_add noted.reports.abandoned
                                    (UScalar.cast .U64 row.send_buffer.len),
                                  pending := true } := by
                              rw [reports]
                              unfold TcpLayerPassiveBackToListen.abandonedReports
                              simp only [guardIff.mpr pos, ↓reduceIte, noted]
                            have notedAb : noted.reports.abandoned = row.reports.abandoned := by
                              cases hset : row.settings.reports <;>
                                simp [noted, TcpEffect.icmpDisposition, hset]
                            have amtPos : 0 < (core.num.U64.saturating_add noted.reports.abandoned
                                (UScalar.cast .U64 row.send_buffer.len)).val := by
                              rw [notedAb]
                              exact Nat.lt_of_lt_of_le pos
                                (TcpLayerTopHandshakeSynRecvEndNextListenSlot.abandoned_total_covers_queue row)
                            have nonempty : rowPendingReports after ≠ [] := by
                              intro empty
                              have member := (TcpLayerTopHandshakeSynRecvEndNextListenSlot.rowPendingReports_replace_abandoned
                                noted _ amtPos _).mpr (Or.inl rfl)
                              unfold rowPendingReports at member empty
                              rw [added] at empty
                              rw [empty] at member
                              exact List.not_mem_nil member
                            rw [show after.reports.pending = true from congrArg conn.Reports.pending added]
                            exact ⟨fun _ => nonempty, fun _ => rfl⟩
                          · have noAb : after.reports = noted.reports := by
                              rw [reports]
                              unfold TcpLayerPassiveBackToListen.abandonedReports
                              simp only [show ¬ (UScalar.cast .U64 row.send_buffer.len > 0#u64) from
                                fun h => pos (guardIff.mp h), ↓reduceIte, noted]
                            cases setting : row.settings.reports
                            case Off =>
                              have kept : after.reports = row.reports := by
                                rw [noAb]
                                simp [noted, TcpEffect.icmpDisposition, setting]
                              unfold rowPendingReports
                              rw [kept]
                              exact pendingBefore at_ row clockedSlot
                            case On =>
                              let tag : conn.IcmpReport := ⟨true, v6, msg.kind, msg.code⟩
                              have added : after.reports = { row.reports with icmp := tag, pending := true } := by
                                rw [noAb]
                                simp [noted, TcpEffect.icmpDisposition, setting, tag]
                              have nonempty : rowPendingReports after ≠ [] := by
                                intro empty
                                have member : Report.icmp v6 msg.kind.val msg.code.val ∈ rowPendingReports after := by
                                  unfold rowPendingReports
                                  rw [added]
                                  exact (rowPendingReports_replace_icmp row tag rfl _).mpr (Or.inl rfl)
                                rw [empty] at member
                                exact List.not_mem_nil member
                              rw [show after.reports.pending = true from congrArg conn.Reports.pending added]
                              exact ⟨fun _ => nonempty, fun _ => rfl⟩
                        have sendMax : row.send.max.val ≤ row.send.iss.val + 1 :=
                          ((hrec.records at_ row hslot).last inc last).2.1.synrecv_max received
                        have entryTime := inc_entries_time_le reads matched.in_names
                          (List.mem_of_getLast? last) clockedRel.clock_inv.host_time_le
                        obtain ⟨pair, hard, notTooBig, flight, mtu⟩ :=
                          opening_hard_icmp_model_inputs reads rows active hft msg v6 (tcpErroredOf e)
                            hardReading rfl hkind_eq.symm hcode_eq.symm hqpair_row qseq pos hqseq_spec
                            hlift ⟨huna_le, hpos_lt⟩
                        have beforeSlot := TcpLayerTopTimersTickSlot.slotInv_of_invs
                          clockedRel.clock_inv clockedRel.host_queue rows timers due clockedSlot
                        obtain ⟨relation, eventsAt, timely, records, cleared⟩ :=
                          passive_hard_icmp_rel_of_settled_slot (b := .Upward (.Error p e))
                            clockedRel reads rows timers due active received passive noFin sendMax
                            update reportFlag adviceFlag
                            generation ends bound reset afterDeferred listening pending msg v6 (tcpErroredOf e)
                            rfl hkind_eq.symm hcode_eq.symm reports hproto6 pair hard notTooBig flight rfl
                            entryTime (mtu s1.clock.val true) (by
                              dsimp only
                              intro cs' lastListen
                              rw [update.clock]
                              subst shape
                              exact passive_hard_icmp_listen_slot_inv beforeSlot received msg v6 rs mask
                                clean (lastListen rfl) noReport noAdvice sound
                                (passive_hard_icmp_listen_readback reads rows active received passive
                                  msg v6 (tcpErroredOf e) rs mask))
                        have atClock : s1.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
                          change eff.val = max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l)
                          rw [heff, hRel.clock_inv.clock_eq, Nat.max_comm]
                        exact ⟨_, relation, atClock ▸ eventsAt, atClock ▸ timely, records,
                          cleared.before_rows rfl⟩
                      have written := hback_of listener
                      have update : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 writeback at_ listener := by
                        refine { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl,
                                 deferred_mask := rfl, deferred_at := rfl, count := written.1, other := ?_,
                                 at_row := ?_ }
                        · intro j other
                          simpa only [other, ↓reduceIte] using written.2 j
                        · simpa only [↓reduceIte] using written.2 at_
                      exact finish listener update ⟨rfl, rfl⟩
                        ⟨rfl, rfl, rfl, rfl, deferred, rfl, rfl⟩ rfl rfl
                  · let notice := { row.reports with
                        icmp := { active := true, ipv6 := v6, kind := msg.kind, code := msg.code },
                        pending := true }
                    let reports := match row.settings.reports with
                      | .Off => row.reports
                      | .On => notice
                    have kept : (eff_i, row1) = (icmp.Effect.Kept,
                        { row with changed := true, reports := reports, incarnation.soft_error := some msg }) := by
                      rw [disposition, icmp_quote_disposition_kept row msg v6 said ordinary opensHard]
                      unfold TcpEffect.icmpDisposition reports notice
                      cases row.settings.reports <;> rfl
                    obtain ⟨heffect, hrow1⟩ := Prod.mk.inj kept
                    have ordinaryNotTooBig : ∀ mtu, said ≠ .TooBig mtu := by
                      intro mtu
                      rcases ordinary with hs | hs <;> simp [hs]
                    have hnq : !(!v6 && msg.kind.val == 4) = true := by
                      obtain ⟨read, hr, nq, _, _⟩ := icmp_reading_spec msg v6
                      have same : read = said := ok_inj (hr.symm.trans hreading)
                      subst read
                      exact nq (by rcases ordinary with hs | hs <;> simp [hs])
                    have keptRun (r : conn.Conn Bf Rn) (shape : row1 = r) :
                        Tcp.report mem s1 e = ok (if r.reports.pending then
                          { s1 with rows := row_mut_back (some r), reports_owed := true, too_big := tb }
                          else { s1 with rows := row_mut_back (some r), too_big := tb }) := by
                      simp only [heffect, shape, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hrep_prefix
                      cases hp : r.reports.pending <;>
                        simpa only [hp, bind_ok, Bool.false_eq_true, ↓reduceIte] using hrep_prefix
                    cases settings : row.settings.reports
                    · let r : conn.Conn Bf Rn := { row with changed := true, incarnation.soft_error := some msg }
                      let s' : Tcp M Bf Rn Rw Ow := if r.reports.pending then
                        { s1 with rows := row_mut_back (some r), reports_owed := true, too_big := tb }
                        else { s1 with rows := row_mut_back (some r), too_big := tb }
                      have shape : row1 = r := by simpa only [reports, settings, notice] using hrow1
                      refine IcmpArrivalRecords.of_native (harr_of s' (keptRun r shape))
                        (clearWrite r (by dsimp [s']; split <;> rfl) (fun _ => rfl)) ?_
                      refine arrive_icmp_matched_quiet
                          (hs'_gen := by dsimp only [s']; split <;> rfl)
                          (hs'_ck := by dsimp only [s']; split <;> rfl) (hs'_am := by dsimp only [s']; split <;> rfl) (hs'_dev := by dsimp only [s']; split <;> rfl)
                          now eff p e at_ row msg v6 true (some msg)
                        hRel hreadsW hrows hnbW hdueW heff (harr_of s' (keptRun r shape)) hslot hft hproto6 hqpair_row rfl hkind_eq hcode_eq
                        hreading (Or.inr (Or.inr (Or.inl ⟨ordinary, settings, rfl, rfl⟩))) ?_
                      refine ⟨by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl,
                        by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl,
                        by dsimp [s']; split <;> rfl, by dsimp [s']; split; exact Or.inl rfl; exact Or.inr rfl,
                        by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> rfl,
                        by dsimp [s']; split <;> rfl, by dsimp [s']; split <;> exact (hback_of r).1,
                        fun j => by dsimp [s']; split <;> exact (hback_of r).2 j⟩
                    · let r : conn.Conn Bf Rn :=
                        { row with changed := true, reports := notice, incarnation.soft_error := some msg }
                      let s' : Tcp M Bf Rn Rw Ow := { s1 with rows := row_mut_back (some r), reports_owed := true, too_big := tb }
                      have shape : row1 = r := by simpa only [reports, settings, notice] using hrow1
                      have hrep : Tcp.report mem s1 e = ok s' := keptRun r shape
                      refine IcmpArrivalRecords.of_native (harr_of s' hrep) (clearWrite r rfl (fun _ => rfl)) ?_
                      refine arrive_icmp_report_on now eff p e at_ row msg v6 (qseq, pos) (qseq, pos) hRel hreadsW hrows hnbW hdueW heff
                        (harr_of s' hrep) hslot hft
                        (sentSyn (Nat.lt_of_le_of_lt huna_le hpos_lt)) hproto6 hqpair_row hqseq_spec rfl hkind_eq
                        hcode_eq hreading ordinaryNotTooBig hnq hlift huna_le hpos_lt
                        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                          (hback_of r).1, (hback_of r).2⟩
                · cases said with
                  | Quench => simp at hcases
                  | Hard => exact (ordinary (Or.inl rfl)).elim
                  | Soft => exact (ordinary (Or.inr rfl)).elim
                  | TooBig mtu =>
                    obtain ⟨reduced, path, _, run, answer, flightAfter⟩ := hcases
                    have legacyQuote (ipv4 : v6 = false) :
                        qtl.val = (tcpErroredOf e).quotedTotalLength ∧
                        qihl.val = (tcpErroredOf e).quotedHeaderLength ∧
                        (tcpErroredOf e).quotedHeaderLength ≤ 60 :=
                      quotedPathHeader ipv4
                    have selectedIPv4 (ipv4 : v6 = false) :
                        quotedNetworkIpv6 row.ends.network = false := by
                      rw [hends_eq]
                      change b = false
                      exact hv6_eq_b.symm.trans ipv4
                    have legacySelection (ipv4 : v6 = false) (zero : mtu = 0#u32) :=
                      path_mtu_legacy_plateau _ _ _ _ (selectedIPv4 ipv4) (zero ▸ path)
                    have selectedFamily : quotedNetworkIpv6 row.ends.network = v6 := by
                      rw [hends_eq]
                      change b = v6
                      exact hv6_eq_b.symm
                    have quoteBounds : e.upper.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length := by
                      by_contra invalid
                      rw [hq_val, ite_eq_right invalid] at hq_ge8
                      simp at hq_ge8
                    have controlBounds : 2 ≤ (tcpErroredOf e).messageLength := hcontrol
                    have marker := path_mtu_wait_marker _ _ _ _ path
                    have cases := too_big_run_cases _ _ _ _ hreading hlift ⟨huna_le, hpos_lt⟩ path run
                    have belowFloor (below : if v6 then mtu < icmp.MTU_MIN_V6
                        else mtu ≠ 0#u32 ∧ mtu < icmp.MTU_MIN_V4) : reduced = row :=
                      ok_inj (path.symm.trans (path_mtu_below_floor
                        mem.coreconvertAsRefSelf_BufferSliceU8Inst
                        mem.coreconvertAsMutSelf_BufferSliceU8Inst
                        mem.coreconvertAsRefSelf_RunsSliceRunInst
                        mem.coreconvertAsMutSelf_RunsSliceRunInst
                        row mtu qtl qihl
                        (by rw [selectedFamily]; exact below)))
                    rcases answer with ⟨rfl, frame⟩ | ⟨rfl, frame⟩
                    rotate_left
                    · obtain ⟨arms, _, begins⟩ := cases.resolve_left fun quiet => nomatch quiet.2.1
                      have reports : row1.reports = row.reports := (selected_too_big_native_effect _ _ _ _
                        (TcpLayerTopAdviceEntry.path_mtu_advised path) frame.afterShape frame.keepsOwed).2.1
                      have stableMarker : row1.incarnation.wait_v6 = row.incarnation.wait_v6 := by
                        rw [frame.afterShape]
                        exact marker
                      let advisedHost : Tcp M Bf Rn Rw Ow := { s1 with
                        rows := row_mut_back (some row1), reports_owed := row.reports.pending || s.reports_owed,
                        advice_owed := true, too_big := tb }
                      have advisedRun : Tcp.report mem s1 e = ok advisedHost := by
                        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true,
                          ↓reduceIte, reports] at hrep_prefix
                        rw [hrep_prefix]
                        cases pending : row.reports.pending <;>
                          simp only [advisedHost, pending, bind_ok, Bool.false_eq_true, ↓reduceIte,
                            Bool.false_or, Bool.true_or]; rfl
                      refine IcmpArrivalRecords.of_native (harr_of advisedHost advisedRun)
                        (clearWrite row1 rfl (fun _ => stableMarker)) ?_
                      exact arrive_icmp_too_big_advised now eff p e hRel hreadsW hrows hnbW hdueW hrec heff
                        hproto6 at_ row reduced row1 row_mut_back hslot hft hqpair_row qseq hqseq_spec
                        msg hmsg hback_of mtu qtl qihl pos hlift huna_le hpos_lt hreading path flightAfter
                        legacyQuote selectedIPv4 tb selectedFamily controlBounds
                        (fun below => by
                          rw [belowFloor below] at arms
                          exact Nat.lt_irrefl _ arms.1)
                        frame arms begins (harr_of advisedHost advisedRun)
                    have nativeEffect := selected_too_big_native_effect _ _ _ _ path
                      frame.afterShape frame.keepsOwed
                    let final : Tcp M Bf Rn Rw Ow :=
                      if row.reports.pending then
                        { s1 with rows := row_mut_back (some row1), reports_owed := true, too_big := tb }
                      else { s1 with rows := row_mut_back (some row1), too_big := tb }
                    have reportRun : Tcp.report mem s1 e = ok final := by
                      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true,
                        ↓reduceIte, nativeEffect.2.1] at hrep_prefix
                      cases pending : row.reports.pending <;>
                        simpa only [final, pending, bind_ok, Bool.false_eq_true, ↓reduceIte] using hrep_prefix
                    have stableMarker : row1.incarnation.wait_v6 = row.incarnation.wait_v6 := by
                      rw [frame.afterShape]
                      exact marker
                    refine IcmpArrivalRecords.of_native (harr_of final reportRun)
                      (clearWrite row1 (by dsimp [final]; split <;> rfl) (fun _ => stableMarker)) ?_
                    by_cases below : if v6 then mtu < icmp.MTU_MIN_V6
                        else mtu ≠ 0#u32 ∧ mtu < icmp.MTU_MIN_V4
                    · have rowEq : row1 = row := frame.unchanged (belowFloor below)
                      have notSoft : (tcpErroredOf e).soft = false := by
                        obtain ⟨said, read, _, _, isMtu⟩ := icmp_reading_spec msg v6
                        have kind := isMtu mtu (ok_inj (read.symm.trans hreading))
                        rcases kind with ⟨hv6, kind⟩ | ⟨hv6, kind, code⟩
                        · simp [IcmpError.soft, hv6, ← hkind_eq, kind]
                        · simp [IcmpError.soft, hv6, ← hkind_eq, ← hcode_eq, kind, code]
                      have noFeedback : ∀ a pre limit, (tcpErroredOf e).pathMtuFeedback a pre limit = none := by
                        intro a pre limit
                        have native := icmp_reading_mtu_wire e msg v6 mtu hmsg controlBounds hreading
                        cases family : v6
                        · have rejected : mtu ≠ 0#u32 ∧ mtu < icmp.MTU_MIN_V4 := by
                            simpa only [family, Bool.false_eq_true, ↓reduceIte] using below
                          have wire : be16At (tcpErroredOf e).rest 2 = mtu.val := by
                            simpa only [family, Bool.false_eq_true, ↓reduceIte] using native.symm
                          apply icmpPathMtuFeedback_ipv4_explicit_none _ _ _ _ family
                          · rw [wire]
                            intro value
                            exact rejected.1 (UScalar.eq_of_val_eq value)
                          · left
                            rw [wire]
                            have belowNative := rejected.2
                            change mtu.val < icmp.MTU_MIN_V4.val at belowNative
                            rw [show icmp.MTU_MIN_V4.val = 68 by rewrite [icmp.MTU_MIN_V4_eq]; decide] at belowNative
                            exact belowNative
                        · have rejected : mtu < icmp.MTU_MIN_V6 := by simpa only [family, ↓reduceIte] using below
                          have wire : be32At (tcpErroredOf e).rest 0 = mtu.val := by
                            simpa only [family, ↓reduceIte] using native.symm
                          apply icmpPathMtuFeedback_ipv6_none _ _ _ _ family
                          left
                          rw [wire]
                          change mtu.val < icmp.MTU_MIN_V6.val at rejected
                          rw [show icmp.MTU_MIN_V6.val = 1280 by rewrite [icmp.MTU_MIN_V6_eq]; decide] at rejected
                          exact rejected
                      refine arrive_icmp_matched_quiet
                          (hs'_gen := by dsimp only [final]; split <;> rfl)
                          (hs'_ck := by dsimp only [final]; split <;> rfl) (hs'_am := by dsimp only [final]; split <;> rfl) (hs'_dev := by dsimp only [final]; split <;> rfl)
                          now eff p e at_ row msg v6 row.changed row.soft_error
                        hRel hreadsW hrows hnbW hdueW heff (harr_of final reportRun) hslot hft hproto6 hqpair_row rfl hkind_eq hcode_eq hreading
                        (Or.inr (Or.inr (Or.inr ⟨notSoft, noFeedback, rfl, rfl⟩))) ?_
                      have rowFrame : ({ row with changed := row.changed, incarnation.soft_error := row.soft_error } :
                          conn.Conn Bf Rn) = row := by cases row; rfl
                      dsimp only [final]
                      rw [rowEq, rowFrame]
                      split
                      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl,
                          (hback_of row).1, (hback_of row).2⟩
                      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, rfl,
                          (hback_of row).1, (hback_of row).2⟩
                    · exact arrive_icmp_too_big_records now eff p e hRel hreadsW hrows hnbW hdueW hrec heff
                        hproto6 at_ row reduced row1 row_mut_back hslot hft hqpair_row qseq hqseq_spec
                        msg hmsg hback_of mtu qtl qihl pos hlift huna_le hpos_lt hreading path flightAfter
                        legacyQuote selectedIPv4 tb selectedFamily controlBounds below frame
                        (cases.imp (And.imp_right And.right)
                          (And.imp_right (And.imp_left Eq.symm))) (harr_of final reportRun)

#print axioms arrive_icmp_records

end TcpLayerTopHandshakeArriveIcmpEnd
