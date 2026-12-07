import Endpoints
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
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
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedOwedMatches
import TcpLayer.Lemmas.Handshake.Open.FlushReset
import TcpLayer.Lemmas.Handshake.Open.Fresh.Active.CallOpenActiveFresh
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Lemmas.Handshake.Open.TsOffset
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.StatusSet.Times
import TcpLayer.Lemmas.Handshake.Trace.CopyIntoFreePreservesLive
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.RowReusable
import TcpLayer.Effect.User.OpenActiveRefusal
import TcpLayer.Effect.Tcp.ConnectConflicts
import TcpLayer.Effect.Tcp.OwedMatchesEnds

/-! # TcpLayerTopHandshakeOpen: the complete CallObl for OpenActive -/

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

/-! ## Complete `CallObl` for `TcpHostCall.OpenActive` -/

variable {M Bf Rn Rw Ow : Type}

theorem call_open_active_impl {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h) :
    CallObl mem laws config key s l h now (.OpenActive row la lp ra rp, data) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  obtain ⟨onet, hnet⟩ := network_of_spec la ra
  cases onet with
  | none => exact call_open_active_refused_invalid_remote now row la lp ra rp data hRel hnet
  | some net =>
    let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
    obtain ⟨o, _, ho, -⟩ := laws.rows.1 s.rows row
    cases o with
    | none => exact call_open_active_refused_no_slot now row la lp ra rp data net hRel hnet ho
    | some c =>
      obtain ⟨cs, -, hrows, -, -⟩ := hRel.witness
      obtain ⟨n_cnt, hcnt_s, -⟩ := hrows.count_ok
      obtain ⟨bconf, hconf, -⟩ := connect_conflicts_spec laws.rows s n_cnt hcnt_s row ends
      cases bconf with
      | true =>
        exact call_open_active_refused_conflicts now row la lp ra rp data net c hRel hnet ho hconf
      | false =>
        by_cases hlis : c.state = .Listen
        · exact call_open_active_refused_listen now row la lp ra rp data net c hRel hnet ho hconf hlis
        · obtain ⟨oref, href, href_ne⟩ := open_active_refusal_spec c ends
          cases oref with
          | some e =>
            exact call_open_active_refused_conn now row la lp ra rp data net c e hRel hnet ho hconf hlis href (href_ne e rfl)
          | none =>
            have hcl : c.state = .Closed :=
              (open_active_refusal_none_facts c ends href).1.resolve_right hlis
            obtain ⟨breus, hreus, hreus_iff⟩ := row_reusable_spec laws s row
            cases breus with
            | false =>
              exact call_open_active_refused_not_reusable now row la lp ra rp data net c hRel hnet ho hconf hlis href hreus
            | true =>
              obtain ⟨bowed, howed⟩ := owed_matches_ends_spec laws s ends hRel.clock_inv.owed_cap_ok
              cases bowed with
              | true =>
                exact call_open_active_refused_owed_matches now row la lp ra rp data net c hRel hnet ho hconf hlis href hreus howed
              | false =>
                obtain ⟨c0, hc0, hgen, hrep0, hrst_cap⟩ := hreus_iff.mp rfl
                rw [ho] at hc0; obtain rfl := Option.some.inj (ok_inj hc0)
                have hrow_lt : row.val < n_cnt.val := by
                  by_contra hge
                  have hnone := laws.rows.2.2.1 s.rows n_cnt row hcnt_s (Nat.le_of_not_lt hge)
                  rw [ho] at hnone; cases ok_inj hnone
                have hslot : SlotSome mem s row c := ⟨n_cnt, hcnt_s, hrow_lt, ho⟩
                obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
                let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
                have hconf1 : Tcp.connect_conflicts mem s1 row ends = ok false := by
                  simpa [TcpEffect.Tcp.connect_conflicts_eq, s1] using hconf
                have hreus1 : Tcp.row_reusable mem s1 row = ok true := by
                  simpa [TcpEffect.Tcp.row_reusable_eq, s1] using hreus
                have howed1 : Tcp.owed_matches_ends mem s1 ends = ok false := by
                  simpa [TcpEffect.Tcp.owed_matches_ends_eq, s1] using howed
                have hc_cl_eq : ({ c with incarnation.state := conn.State.Closed } : conn.Conn Bf Rn) = c := by
                  rw [← show c.incarnation.state = .Closed from hcl]
                cases hrst : c.reset with
                | None =>
                  exact call_open_active_fresh now row la lp ra rp data net c hRel
                    hnet hslot hcl hrst hgen hrep0 hconf href howed
                | Owed ends_o sq tos hop ts_p ts_v ts_e =>
                  have hcap : s.owed_len.val < ((owedLaw laws).view s.owed).length :=
                    hrst_cap (by rw [hrst]; simp)
                  obtain ⟨s_fl, hfl, hfl_clk, hcnt_fl, hrow_fl, hslot_fl, hRel_fl, hOT_fl⟩ :=
                    step_flush_row_reset_owed now eff row c ends_o sq tos hop ts_p ts_v ts_e hRel heff hslot hcl hrst hcap
                  have hgen_fl : s_fl.generation = s.generation := by rw [TcpLayerGeneration.flush_row_reset_generation hfl]
                  let row_fl : conn.Conn Bf Rn := { c with incarnation.state := .Closed, owes := false, reset := .None }
                  let ev_fl : CallsEv Msg := .flushAbort t (slotRecordId row c)
                  have heff_fl : eff.val = max s_fl.clock.val (callTime now) := by
                    rw [hfl_clk, heff]; omega
                  have hconf_fl : Tcp.connect_conflicts mem s_fl row ends = ok false := by
                    obtain ⟨bc, hbc, hbc_iff⟩ := connect_conflicts_spec laws.rows s_fl n_cnt (hcnt_fl.trans hcnt_s) row ends
                    cases bc with
                    | false => exact hbc
                    | true =>
                      exfalso
                      obtain ⟨j, rj, hjr, hsj, hft, heq⟩ := hbc_iff.mp rfl
                      obtain ⟨n2, hn2, hj_lt, hrj⟩ := hsj
                      rw [hcnt_fl] at hn2; rw [hrow_fl j] at hrj; simp only [hjr, ↓reduceIte] at hrj
                      obtain ⟨bc0, hbc0, hbc0_iff⟩ := connect_conflicts_spec laws.rows s n_cnt hcnt_s row ends
                      rw [hconf] at hbc0; obtain rfl := ok_inj hbc0
                      exact absurd (hbc0_iff.mpr ⟨j, rj, hjr, ⟨n2, hn2, hj_lt, hrj⟩, hft, heq⟩) (by decide)
                  have href_fl : user.Conn.open_active_refusal row_fl ends = ok none := by
                    simp only [TcpEffect.open_active_refusal_eq, TcpEffect.openActiveRefusal] at href ⊢
                    simpa [row_fl, hcl] using href
                  have hs_fl_eq : ({ s_fl with clock := eff } : Tcp M Bf Rn Rw Ow) = s_fl := by
                    cases s_fl; simp at hfl_clk; subst hfl_clk; rfl
                  obtain ⟨ts_off, hts_off, hts_val⟩ := ts_offset_spec s_fl.key ends
                  have hts_sync :
                      ts_off.val = (tcpTsOffset key (netOf net) (UInt16.ofNat lp.val) (UInt16.ofNat rp.val)) % 4294967296 := by
                    rw [hRel_fl.clock_inv.key_eq] at hts_val; dsimp only [ends] at hts_val; cases net <;> exact hts_val
                  obtain ⟨g, row', back, ev, hg, hmut, hoa, hev_t, hRel'', hfw⟩ :=
                    step_fresh_open_active (s_in := s_fl) now eff row la lp ra rp net data row_fl
                    hRel_fl heff_fl (by rw [hs_fl_eq]; exact tcpRowsEquiv_refl mem s_fl)
                    hnet hslot_fl rfl rfl (by rw [hgen_fl]; exact hgen) hrep0 hconf_fl href_fl ts_off hts_sync
                  let row'' : conn.Conn Bf Rn := { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
                  let s'' : Tcp M Bf Rn Rw Ow := { s_fl with rows := back (some row''), generation := g }
                  have hclk_eq_fl : r.clock (l ++ [ev_fl]) now = t := by
                    have hlat_fl : r.latest (l ++ [ev_fl]) = t := latest_append_eq_clock l ev_fl now rfl
                    change max (callTime now) (r.latest (l ++ [ev_fl])) = max (callTime now) (r.latest l)
                    rw [hlat_fl]; change max (callTime now) (max (callTime now) (r.latest l)) = max (callTime now) (r.latest l); omega
                  rw [hclk_eq_fl] at hev_t hfw
                  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) =
                      ok ((.Named { row := row, generation := g }, []), s'') :=
                    tcpHostApi_call_eq (by
                      simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
                      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
                      have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
                      have hrow1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows row = ok (some c) := ho
                      rw [hs1]
                      simp only [TcpEffect.Tcp.host_open_active_eq]
                      rw [hnet, bind_ok]; dsimp only
                      rw [hends, hrow1, bind_ok]; dsimp only
                      simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
                      rw [hconf1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [show c.incarnation.state = .Closed from hcl]
                      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                      rw [hc_cl_eq, href, bind_ok]; dsimp only
                      rw [hreus1, bind_ok]; simp only [↓reduceIte]
                      rw [howed1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [hfl, bind_ok, hts_off, bind_ok, hg, bind_ok, hmut, bind_ok]
                      simp only [uncurry_apply_pair]
                      rw [hoa, bind_ok]
                      simp only [bind_ok, uncurry_apply_pair]
                      rfl)
                  have hRel_comb : TcpTopRel mem laws config key s'' (l ++ [ev_fl, ev])
                      (h ++ [.above (.call (.OpenActive row la lp ra rp, data)),
                             .up (.answer (.Named { row := row, generation := g }, []))]) := by
                    simpa [List.append_assoc] using hRel''
                  have hAt : r.At t [ev_fl, ev] := fun e he' t' ht' => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
                    rcases he' with rfl | rfl
                    · simp [r, Rfc.time, tcpHostForm, HostCalls.form, ev_fl, CallsEv.time] at ht'; exact ht'.symm
                    · change e.time = some t' at ht'; rw [hev_t] at ht'; exact (Option.some.inj ht').symm
                  have hOT : OnTime r l [ev_fl, ev] t t := fun recoverable => by
                    simpa [List.append_assoc] using hfw (hOT_fl recoverable)
                  exact ⟨(.Named { row := row, generation := g }, []), s'', [ev_fl, ev], hcall, hRel_comb, hAt, hOT⟩

end TcpLayerTopHandshakeOpen
