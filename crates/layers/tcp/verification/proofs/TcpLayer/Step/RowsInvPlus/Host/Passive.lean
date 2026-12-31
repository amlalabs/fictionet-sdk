import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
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
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.StatusSet.Times
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import TcpLayer.Lemmas.RowsInvPlus.Host.FlushReset
import TcpLayer.Lemmas.RowsInvPlus.Host.Fresh.Passive.CallOpenPassiveFreshPlus
import TcpLayer.Lemmas.RowsInvPlus.Host.Fresh.Passive.StepFreshOpenPassivePlus
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Start.RowPlaces
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.RowReusable
import TcpLayer.Effect.Tcp.HostOpenPassive
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowsInvPlusHost: call_open_passive over TcpTopInvPlus -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section OpenCalls

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- **Field 8 (`call_open_passive`) — EXACT `RecordsPreserved.call_open_passive` signature.** -/
theorem call_open_passive_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (data : Slice U8)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    CallSteps mem laws config key cookieKey deviceMtu s l h now (.OpenPassive row lp bound, data)
      (openPassiveSteps mem s row lp bound data) := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  obtain ⟨cb, hcb, -⟩ := TcpLayerTopHandshakeHostSpecs.bound_of_spec bound
  obtain ⟨filled, memory⟩ := TcpEffect.Tcp.has_memory_returns laws s row
  cases filled with
  | false =>
    obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
    let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
    have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data) =
        ok ((.Refused .InsufficientResources, []), s1) :=
      TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
        simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
        have memory1 : Tcp.has_memory mem s1 row = ok false := memory
        have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
        rw [hs1]; simp only [TcpEffect.Tcp.host_open_passive_eq, s1, hcb, memory1, bind_ok,
          Bool.false_eq_true, ↓reduceIte])
    exact callSteps_of_refused now eff (.OpenPassive row lp bound) data
      .InsufficientResources .insufficientResources H heff hcall
      (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) trivial
  | true =>
    obtain ⟨_, _, ho, -⟩ := laws.rows.1 s.rows row
    obtain ⟨c, rfl⟩ := TcpEffect.Tcp.row_of_has_memory memory ho
    obtain ⟨cs, -, hRows, -, -⟩ := H.witness
    obtain ⟨n_cnt, hcnt_s, -⟩ := hRows.1.count_ok
    obtain ⟨oref, href, href_cl, href_ne⟩ := TcpLayerTopHandshakeOpen.open_passive_refusal_spec c
    cases oref with
    | some e =>
      obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
      let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
      obtain ⟨te, hte, hmatch_fn, -⟩ := TcpLayerTopHandshakeHostSpecs.tcp_error_of_spec e
      obtain ⟨err, herr⟩ := hmatch_fn (href_ne e rfl)
      have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data) =
          ok ((.Refused te, []), s1) :=
        TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
          simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
          have memory1 : Tcp.has_memory mem s1 row = ok true := memory
          have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
          rw [hs1]; simp only [TcpEffect.Tcp.host_open_passive_eq, s1, hcb, memory1, ho, href, hte, bind_ok,
            uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte])
      exact callSteps_of_refused now eff (.OpenPassive row lp bound) data
        te err H heff hcall (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) herr
    | none =>
      have hcl : c.state = .Closed := href_cl rfl
      obtain ⟨breus, hreus, hreus_iff⟩ := TcpLayerTopHandshakeSpecs.row_reusable_spec laws s row
      cases breus with
      | false =>
        obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
        let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
        have hreus1 : Tcp.row_reusable mem s1 row = ok false := by simpa [TcpEffect.Tcp.row_reusable_eq, s1] using hreus
        have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data) =
            ok ((.Refused .InsufficientResources, []), s1) :=
          TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
            simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
            have memory1 : Tcp.has_memory mem s1 row = ok true := memory
            have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
            rw [hs1]; simp only [TcpEffect.Tcp.host_open_passive_eq, s1, hcb, memory1, ho, href, hreus1, bind_ok,
              uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte])
        exact callSteps_of_refused now eff (.OpenPassive row lp bound) data
          .InsufficientResources .insufficientResources H heff hcall
          (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) trivial
      | true =>
        obtain ⟨c0, hc0, hgen, hrep0, hrst_cap⟩ := hreus_iff.mp rfl
        rw [ho] at hc0; obtain rfl := Option.some.inj (ok_inj hc0)
        have hrow_lt : row.val < n_cnt.val := by
          by_contra hge
          have hnone := laws.rows.2.2.1 s.rows n_cnt row hcnt_s (Nat.le_of_not_lt hge)
          rw [ho] at hnone; cases ok_inj hnone
        have hslot : SlotSome mem s row c := ⟨n_cnt, hcnt_s, hrow_lt, ho⟩
        cases hrst : c.reset with
        | None => exact call_open_passive_fresh_plus now row lp bound cb data c H hcb memory hslot hcl hrst hgen hrep0
        | Owed ends sq tos hop ts_p ts_v ts_e =>
          obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
          let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
          have hreus1 : Tcp.row_reusable mem s1 row = ok true := by simpa [TcpEffect.Tcp.row_reusable_eq, s1] using hreus
          have hcap : s.owed_len.val < ((owedLaw laws).view s.owed).length := hrst_cap (by rw [hrst]; simp)
          obtain ⟨s_fl, hfl, hfl_clk, hcnt_fl, hrow_fl, hslot_fl, hPlus_fl, hOT_fl⟩ :=
            step_flush_row_reset_owed_plus now eff row c ends sq tos hop ts_p ts_v ts_e H heff hslot hcl hrst hcap
          have hgen_fl : s_fl.generation = s.generation := by rw [TcpLayerGeneration.flush_row_reset_generation hfl]
          let row_fl : conn.Conn Bf Rn := { c with incarnation.state := .Closed, owes := false, reset := .None }
          let ev_fl : CallsEv Msg := .flushAbort t (slotRecordId row c)
          have heff_fl : eff.val = max s_fl.clock.val (callTime now) := by rw [hfl_clk, heff]; omega
          have hs_fl_eq : ({ s_fl with clock := eff } : Tcp M Bf Rn Rw Ow) = s_fl := by
            cases s_fl; simp at hfl_clk; subst hfl_clk; rfl
          obtain ⟨g, row', back, ev, hg, hmut, hop2, event, hPlus', hfw⟩ :=
            step_fresh_open_passive_plus (s_in := s_fl) now eff row lp bound cb data row_fl
              hPlus_fl heff_fl (by rw [hs_fl_eq]; exact TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s_fl)
              hcb hslot_fl rfl rfl (by rw [hgen_fl]; exact hgen) hrep0
          let s' : Tcp M Bf Rn Rw Ow := { s_fl with rows := back (some row'), generation := g }
          have hclk_eq_fl : r.clock (l ++ [ev_fl]) now = t := by
            have hlat_fl : r.latest (l ++ [ev_fl]) = t :=
              TcpLayerTopHandshakeStatusSet.latest_append_eq_clock l ev_fl now rfl
            change max (callTime now) (r.latest (l ++ [ev_fl])) = max (callTime now) (r.latest l)
            rw [hlat_fl]; change max (callTime now) (max (callTime now) (r.latest l)) = max (callTime now) (r.latest l); omega
          rw [hclk_eq_fl] at event hfw
          have hev_t : ev.time = some t := by rw [event]; rfl
          have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data) =
              ok ((.Named { row := row, generation := g }, []), s') :=
            TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
              simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
              have memory1 : Tcp.has_memory mem s1 row = ok true := memory
              have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
              rw [hs1]; simp only [TcpEffect.Tcp.host_open_passive_eq]
              simp only [hcb, s1, memory1, ho, href, hreus1, hfl, hg, hmut, hop2, bind_ok, uncurry_apply_pair,
                ↓reduceIte]
              rfl)
          have hPlus_comb : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ [ev_fl, ev])
              (h ++ [.above (.call (.OpenPassive row lp bound, data)),
                     .up (.answer (.Named { row := row, generation := g }, []))]) := by
            simpa [List.append_assoc] using hPlus'
          have hAt : r.At t [ev_fl, ev] := fun e he' t' ht' => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
            rcases he' with rfl | rfl
            · simp [r, Rfc.time, tcpHostForm, HostCalls.form, ev_fl, CallsEv.time] at ht'; exact ht'.symm
            · change e.time = some t' at ht'; rw [hev_t] at ht'; exact (Option.some.inj ht').symm
          have hOT : OnTime r l [ev_fl, ev] t t := fun recoverable => by
            simpa [List.append_assoc] using hfw (hOT_fl recoverable)
          exact .intro hcall (by simp only [openPassiveSteps, resetSteps, rowAt_of_read ho, hrst, event]; rfl)
            hPlus_comb hAt hOT

end OpenCalls

#print axioms call_open_passive_plus

end TcpLayerTopRowsInvPlusHost
