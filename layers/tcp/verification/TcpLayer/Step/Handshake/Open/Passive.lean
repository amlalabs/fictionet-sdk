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
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedOwedMatches
import TcpLayer.Lemmas.Handshake.Open.FlushReset
import TcpLayer.Lemmas.Handshake.Open.Fresh.Passive.CallOpenPassiveFresh
import TcpLayer.Lemmas.Handshake.Open.Fresh.Passive.StepFreshOpenPassive
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Handshake.Open.PassiveRefused
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.StatusSet.Times
import TcpLayer.Lemmas.Scoreboard

/-! # TcpLayerTopHandshakeOpen: the complete CallObl for OpenPassive -/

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
open TcpLayerTopHandshakeStatusSet
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeOpen
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

/-! ## Complete `CallObl` for `TcpHostCall.OpenPassive` -/

variable {M Bf Rn Rw Ow : Type}

theorem call_open_passive_impl {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (data : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h) :
    CallObl mem laws config key s l h now (.OpenPassive row lp bound, data) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  obtain ⟨cb, hcb, -⟩ := bound_of_spec bound
  obtain ⟨o, _, ho, -⟩ := laws.rows.1 s.rows row
  cases o with
  | none => exact call_open_passive_refused_no_slot now row lp bound data hRel ho
  | some c =>
    obtain ⟨cs, -, hrows, -, -⟩ := hRel.witness
    obtain ⟨n_cnt, hcnt_s, -⟩ := hrows.count_ok
    obtain ⟨bconf, hconf, -⟩ := listen_conflicts_spec laws.rows s n_cnt hcnt_s row lp cb
    cases bconf with
    | true => exact call_open_passive_refused_port_in_use now row lp bound cb data c hRel hcb ho hconf
    | false =>
      obtain ⟨oref, href, href_cl, href_ne⟩ := open_passive_refusal_spec c
      cases oref with
      | some e =>
        exact call_open_passive_refused_conn now row lp bound cb data c e hRel hcb ho hconf href (href_ne e rfl)
      | none =>
        have hcl : c.state = .Closed := href_cl rfl
        obtain ⟨breus, hreus, hreus_iff⟩ := row_reusable_spec laws s row
        cases breus with
        | false =>
          exact call_open_passive_refused_not_reusable now row lp bound cb data c hRel hcb ho hconf href hreus
        | true =>
          obtain ⟨c0, hc0, hgen, hrep0, hrst_cap⟩ := hreus_iff.mp rfl
          rw [ho] at hc0; obtain rfl := Option.some.inj (ok_inj hc0)
          have hrow_lt : row.val < n_cnt.val := by
            by_contra hge
            have hnone := laws.rows.2.2.1 s.rows n_cnt row hcnt_s (Nat.le_of_not_lt hge)
            rw [ho] at hnone; cases ok_inj hnone
          have hslot : SlotSome mem s row c := ⟨n_cnt, hcnt_s, hrow_lt, ho⟩
          obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
          let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
          have hconf1 : Tcp.listen_conflicts mem s1 row lp cb = ok false := by
            simpa [Tcp.listen_conflicts, s1] using hconf
          have hreus1 : Tcp.row_reusable mem s1 row = ok true := by
            simpa [Tcp.row_reusable, s1] using hreus
          cases hrst : c.reset with
          | None =>
            exact call_open_passive_fresh now row lp bound cb data c hRel
              hcb hslot hcl hrst hgen hrep0 hconf
          | Owed ends sq tos hop ts_p ts_v ts_e =>
            have hcap : s.owed_len.val < ((owedLaw laws).view s.owed).length :=
              hrst_cap (by rw [hrst]; simp)
            obtain ⟨s_fl, hfl, hfl_clk, hcnt_fl, hrow_fl, hslot_fl, hRel_fl, hOT_fl⟩ :=
              step_flush_row_reset_owed now eff row c ends sq tos hop ts_p ts_v ts_e hRel heff hslot hcl hrst hcap
            have hgen_fl : s_fl.generation = s.generation := by rw [TcpLayerGeneration.flush_row_reset_generation hfl]
            let row_fl : conn.Conn Bf Rn := { c with incarnation.state := .Closed, owes := false, reset := .None }
            let ev_fl : CallsEv Msg := .flushAbort t (slotRecordId row c)
            have heff_fl : eff.val = max s_fl.clock.val (callTime now) := by
              rw [hfl_clk, heff]; omega
            have hconf_fl : Tcp.listen_conflicts mem s_fl row lp cb = ok false := by
              obtain ⟨bc, hbc, hbc_iff⟩ := listen_conflicts_spec laws.rows s_fl n_cnt (hcnt_fl.trans hcnt_s) row lp cb
              cases bc with
              | false => exact hbc
              | true =>
                exfalso
                obtain ⟨j, rj, hjr, hsj, hjl, hjp, hov⟩ := hbc_iff.mp rfl
                obtain ⟨n2, hn2, hj_lt, hrj⟩ := hsj
                rw [hcnt_fl] at hn2; rw [hrow_fl j] at hrj; simp only [hjr, ↓reduceIte] at hrj
                obtain ⟨bc0, hbc0, hbc0_iff⟩ := listen_conflicts_spec laws.rows s n_cnt hcnt_s row lp cb
                rw [hconf] at hbc0; obtain rfl := ok_inj hbc0
                exact absurd (hbc0_iff.mpr ⟨j, rj, hjr, ⟨n2, hn2, hj_lt, hrj⟩, hjl, hjp, hov⟩) (by decide)
            have hs_fl_eq : ({ s_fl with clock := eff } : Tcp M Bf Rn Rw Ow) = s_fl := by
              cases s_fl; simp at hfl_clk; subst hfl_clk; rfl
            obtain ⟨g, row', back, ev, hg, hmut, hop2, hev_t, hRel', hfw⟩ :=
              step_fresh_open_passive (s_in := s_fl) now eff row lp bound cb data row_fl
              hRel_fl heff_fl (by rw [hs_fl_eq]; exact tcpRowsEquiv_refl mem s_fl)
              hcb hslot_fl rfl rfl (by rw [hgen_fl]; exact hgen) hrep0 hconf_fl
            let s' : Tcp M Bf Rn Rw Ow := { s_fl with rows := back (some row'), generation := g }
            have hclk_eq_fl : r.clock (l ++ [ev_fl]) now = t := by
              have hlat_fl : r.latest (l ++ [ev_fl]) = t := latest_append_eq_clock l ev_fl now rfl
              change max (callTime now) (r.latest (l ++ [ev_fl])) = max (callTime now) (r.latest l)
              rw [hlat_fl]; change max (callTime now) (max (callTime now) (r.latest l)) = max (callTime now) (r.latest l); omega
            rw [hclk_eq_fl] at hev_t hfw
            have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data) =
                ok ((.Named { row := row, generation := g }, []), s') :=
              tcpHostApi_call_eq (by
                unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
                have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
                rw [hs1]
                unfold Tcp.host_open_passive
                simp only [hcb, s1, ho, hconf1, href, hreus1, hfl, hg, hmut, hop2, bind_ok, uncurry_apply_pair,
                  core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
                rfl)
            have hRel_comb : TcpTopRel mem laws config key s' (l ++ [ev_fl, ev])
                (h ++ [.above (.call (.OpenPassive row lp bound, data)),
                       .up (.answer (.Named { row := row, generation := g }, []))]) := by
              simpa [List.append_assoc] using hRel'
            have hAt : r.At t [ev_fl, ev] := fun e he' t' ht' => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
              rcases he' with rfl | rfl
              · simp [r, Rfc.time, tcpHostForm, HostCalls.form, ev_fl, CallsEv.time] at ht'; exact ht'.symm
              · change e.time = some t' at ht'; rw [hev_t] at ht'; exact (Option.some.inj ht').symm
            have hOT : OnTime r l [ev_fl, ev] t t := fun recoverable => by
              simpa [List.append_assoc] using hfw (hOT_fl recoverable)
            exact ⟨(.Named { row := row, generation := g }, []), s', [ev_fl, ev], hcall, hRel_comb, hAt, hOT⟩

end TcpLayerTopHandshakeOpen
