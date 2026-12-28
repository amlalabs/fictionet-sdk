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
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.StatusSet.Times
import TcpLayer.Lemmas.Handshake.Trace.CopyIntoFreePreservesLive
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import TcpLayer.Lemmas.RowsInvPlus.Host.FlushReset
import TcpLayer.Lemmas.RowsInvPlus.Host.Fresh.Active
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.RowReusable
import TcpLayer.Effect.User.OpenActiveRefusal
import TcpLayer.Effect.Tcp.ConnectConflicts
import TcpLayer.Effect.Tcp.OwedMatchesEnds
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Open.V6Admits

/-! # TcpLayerTopRowsInvPlusHost: call_open_active over TcpTopInvPlus -/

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
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Field 9 (`call_open_active`) — EXACT `RecordsPreserved.call_open_active` signature.** -/
theorem call_open_active_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data : Slice U8)
    (hadm : TcpProtoSpec.HostCalls.tcpAdmits deviceMtu (.OpenActive row la lp ra rp, data))
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    CallSteps mem laws config key cookieKey deviceMtu s l h now (.OpenActive row la lp ra rp, data)
      (openActiveSteps mem s row la lp ra rp data) := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  obtain ⟨onet, hnet⟩ := TcpLayerTopHandshakeOpen.network_of_spec la ra
  cases onet with
  | none =>
    obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
    let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
    have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) =
        ok ((.Refused .InvalidRemote, []), s1) :=
      TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
        simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
        have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
        rw [hs1]; simp only [TcpEffect.Tcp.host_open_active_eq, hnet, bind_ok, uncurry_apply_pair])
    exact callSteps_of_refused now eff (.OpenActive row la lp ra rp) data
      .InvalidRemote .invalidRemote H heff hcall (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) trivial
  | some net =>
    let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
    obtain ⟨o, _, ho, -⟩ := laws.rows.1 s.rows row
    cases o with
    | none =>
      obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
      let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
      have hrows : s1.rows = s.rows := rfl
      have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) =
          ok ((.Refused .InsufficientResources, []), s1) :=
        TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
          simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
          have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
          rw [hs1]; simp only [Tcp.host_open_active, hrows, hnet, ho, bind_ok, uncurry_apply_pair,
            core.option.Option.is_none, Option.isNone, ↓reduceIte])
      exact callSteps_of_refused now eff (.OpenActive row la lp ra rp) data
        .InsufficientResources .insufficientResources H heff hcall
        (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) trivial
    | some c =>
      obtain ⟨cs, -, hRows, -, -⟩ := H.witness
      obtain ⟨n_cnt, hcnt_s, -⟩ := hRows.1.count_ok
      obtain ⟨bconf, hconf, -⟩ := TcpLayerTopHandshakeSpecs.connect_conflicts_spec laws.rows s n_cnt hcnt_s row ends
      cases bconf with
      | true =>
        obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
        let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
        have hrows : s1.rows = s.rows := rfl
        have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
        have hconf1 : Tcp.connect_conflicts mem s1 row ends = ok true := by simpa [TcpEffect.Tcp.connect_conflicts_eq, s1] using hconf
        have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) =
            ok ((.Refused .ConnectionAlreadyExists, []), s1) :=
          TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
            simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
            have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
            rw [hs1]; simp only [Tcp.host_open_active, hrows, hnet, ho, hends, hconf1, bind_ok, uncurry_apply_pair,
              core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
        exact callSteps_of_refused now eff (.OpenActive row la lp ra rp) data
          .ConnectionAlreadyExists .connectionAlreadyExists H heff hcall
          (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) trivial
      | false =>
        by_cases hlis : c.state = .Listen
        · obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
          let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
          have hrows : s1.rows = s.rows := rfl
          have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
          have hlis' : c.incarnation.state = .Listen := hlis
          have hconf1 : Tcp.connect_conflicts mem s1 row ends = ok false := by simpa [TcpEffect.Tcp.connect_conflicts_eq, s1] using hconf
          have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) =
              ok ((.Refused .InsufficientResources, []), s1) :=
            TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
              simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
              have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
              rw [hs1]; simp only [Tcp.host_open_active, hrows, hnet, ho, hends, hconf1, hlis', bind_ok, uncurry_apply_pair,
                core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
          exact callSteps_of_refused now eff (.OpenActive row la lp ra rp) data
            .InsufficientResources .insufficientResources H heff hcall
            (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) trivial
        · obtain ⟨oref, href, href_ne⟩ := TcpLayerTopHandshakeOpen.open_active_refusal_spec c ends
          cases oref with
          | some e =>
            obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
            let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
            have hrows : s1.rows = s.rows := rfl
            have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
            have hconf1 : Tcp.connect_conflicts mem s1 row ends = ok false := by simpa [TcpEffect.Tcp.connect_conflicts_eq, s1] using hconf
            obtain ⟨te, hte, hmatch_fn, -⟩ := TcpLayerTopHandshakeHostSpecs.tcp_error_of_spec e
            obtain ⟨err, herr⟩ := hmatch_fn (href_ne e rfl)
            have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) =
                ok ((.Refused te, []), s1) :=
              TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
                simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
                have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
                rw [hs1]
                cases hst : c.incarnation.state with
                | Listen => exact absurd hst hlis
                | Closed | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
                  have hc_eq : ({ c with incarnation.state := c.incarnation.state } : conn.Conn Bf Rn) = c := rfl
                  simp only [Tcp.host_open_active, hrows, hnet, ho, hends, hconf1, hst,
                    bind_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
                  rw [← hst, hc_eq, href, bind_ok]; simp only [hte, bind_ok, uncurry_apply_pair])
            exact callSteps_of_refused now eff (.OpenActive row la lp ra rp) data
              te err H heff hcall (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) herr
          | none =>
            have hcl : c.state = .Closed :=
              (TcpLayerTopHandshakeTrace.open_active_refusal_none_facts c ends href).1.resolve_right hlis
            obtain ⟨breus, hreus, hreus_iff⟩ := TcpLayerTopHandshakeSpecs.row_reusable_spec laws s row
            cases breus with
            | false =>
              obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
              let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
              have hrows : s1.rows = s.rows := rfl
              have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
              have hconf1 : Tcp.connect_conflicts mem s1 row ends = ok false := by simpa [TcpEffect.Tcp.connect_conflicts_eq, s1] using hconf
              have hreus1 : Tcp.row_reusable mem s1 row = ok false := by simpa [TcpEffect.Tcp.row_reusable_eq, s1] using hreus
              have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) =
                  ok ((.Refused .InsufficientResources, []), s1) :=
                TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
                  simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
                  have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
                  rw [hs1]
                  have hst : c.incarnation.state = .Closed := hcl
                  have hc_cl : ({ c with incarnation.state := conn.State.Closed } : conn.Conn Bf Rn) = c := by rw [← hst]
                  simp only [Tcp.host_open_active, hrows, hnet, ho, hends, hconf1, hst,
                    bind_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
                  rw [hc_cl, href, bind_ok]; simp only [hreus1, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte])
              exact callSteps_of_refused now eff (.OpenActive row la lp ra rp) data
                .InsufficientResources .insufficientResources H heff hcall
                (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) trivial
            | true =>
              obtain ⟨bowed, howed, -⟩ := TcpLayerTopHandshakeSpecs.owed_matches_ends_spec laws s ends
                H.clock_inv.owed_cap_ok H.clock_inv.owed_start_lt H.clock_inv.owed_len_le
              cases bowed with
              | true =>
                obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
                let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
                have hrows : s1.rows = s.rows := rfl
                have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
                have hconf1 : Tcp.connect_conflicts mem s1 row ends = ok false := by simpa [TcpEffect.Tcp.connect_conflicts_eq, s1] using hconf
                have hreus1 : Tcp.row_reusable mem s1 row = ok true := by simpa [TcpEffect.Tcp.row_reusable_eq, s1] using hreus
                have howed1 : Tcp.owed_matches_ends mem s1 ends = ok true := by simpa [TcpEffect.Tcp.owed_matches_ends_eq, s1] using howed
                have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) =
                    ok ((.Refused .InsufficientResources, []), s1) :=
                  TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
                    simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
                    have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
                    rw [hs1]
                    have hst : c.incarnation.state = .Closed := hcl
                    have hc_cl : ({ c with incarnation.state := conn.State.Closed } : conn.Conn Bf Rn) = c := by rw [← hst]
                    simp only [Tcp.host_open_active, hrows, hnet, ho, hends, hconf1, hst,
                      bind_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
                    rw [hc_cl, href, bind_ok]; simp only [hreus1, howed1, bind_ok, uncurry_apply_pair, ↓reduceIte])
                exact callSteps_of_refused now eff (.OpenActive row la lp ra rp) data
                  .InsufficientResources .insufficientResources H heff hcall
                  (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) trivial
              | false =>
                obtain ⟨c0, hc0, hgen, hrep0, hrst_cap⟩ := hreus_iff.mp rfl
                rw [ho] at hc0; obtain rfl := Option.some.inj (ok_inj hc0)
                have hrow_lt : row.val < n_cnt.val := by
                  by_contra hge
                  have hnone := laws.rows.2.2.1 s.rows n_cnt row hcnt_s (Nat.le_of_not_lt hge)
                  rw [ho] at hnone; cases ok_inj hnone
                have hslot : SlotSome mem s row c := ⟨n_cnt, hcnt_s, hrow_lt, ho⟩
                cases hrst : c.reset with
                | None =>
                  exact call_open_active_fresh_plus now row la lp ra rp data net c H
                    hnet (TcpLayerTopHandshakeOpen.v6Device_of_admits hadm hnet) hslot hcl hrst hgen hrep0 hconf href howed
                | Owed ends_o sq tos hop ts_p ts_v ts_e =>
                  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
                  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
                  have hconf1 : Tcp.connect_conflicts mem s1 row ends = ok false := by simpa [TcpEffect.Tcp.connect_conflicts_eq, s1] using hconf
                  have hreus1 : Tcp.row_reusable mem s1 row = ok true := by simpa [TcpEffect.Tcp.row_reusable_eq, s1] using hreus
                  have howed1 : Tcp.owed_matches_ends mem s1 ends = ok false := by simpa [TcpEffect.Tcp.owed_matches_ends_eq, s1] using howed
                  have hc_cl_eq : ({ c with incarnation.state := conn.State.Closed } : conn.Conn Bf Rn) = c := by
                    rw [← show c.incarnation.state = .Closed from hcl]
                  by_cases stopped : TcpEffect.deviceMss net deviceMtu = 0#u64 ∨ lp = 0#u16
                  · let te : fictionet_interface_streams.tcp.TcpError :=
                      if TcpEffect.deviceMss net deviceMtu = 0#u64 then .InsufficientResources else .ConnectionIllegal
                    let err : CallError :=
                      if TcpEffect.deviceMss net deviceMtu = 0#u64 then .insufficientResources else .connectionIllegal
                    have matched : tcpErrorMatches te err := by
                      by_cases zero : TcpEffect.deviceMss net deviceMtu = 0#u64 <;>
                        simp [te, err, zero, tcpErrorMatches]
                    have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) =
                        ok ((.Refused te, []), s1) :=
                      TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
                        simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
                        have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
                        have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
                        have hrow1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows row = ok (some c) := ho
                        rw [hs1, H.clock_inv.device_mtu_eq]; simp only [TcpEffect.Tcp.host_open_active_eq]
                        rw [hnet, bind_ok]; dsimp only
                        rw [hends, hrow1, bind_ok]; dsimp only
                        simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
                        rw [hconf1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
                        rw [show c.incarnation.state = .Closed from hcl]
                        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                        rw [hc_cl_eq, href, bind_ok]; dsimp only
                        rw [hreus1, bind_ok]; simp only [↓reduceIte]
                        rw [howed1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
                        by_cases zero : TcpEffect.deviceMss net deviceMtu = 0#u64
                        · simp only [te, zero, ↓reduceIte]
                        · have localZero := stopped.resolve_left zero
                          simp only [te, zero, localZero, ↓reduceIte])
                    exact callSteps_of_refused now eff (.OpenActive row la lp ra rp) data
                      te err H heff hcall
                      (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) matched
                  have hzero : TcpEffect.deviceMss net deviceMtu ≠ 0#u64 := fun zero => stopped (.inl zero)
                  have hport : lp ≠ 0#u16 := fun zero => stopped (.inr zero)
                  have hpos : 0 < (TcpEffect.deviceMss net deviceMtu).val := by
                    rcases Nat.eq_zero_or_pos (TcpEffect.deviceMss net deviceMtu).val with h0 | h0
                    · exact absurd (UScalar.eq_of_val_eq (by rw [h0]; rfl)) hzero
                    · exact h0
                  have hcap : s.owed_len.val < ((owedLaw laws).view s.owed).length := hrst_cap (by rw [hrst]; simp)
                  obtain ⟨s_fl, hfl, hfl_clk, hcnt_fl, hrow_fl, hslot_fl, hPlus_fl, hOT_fl⟩ :=
                    step_flush_row_reset_owed_plus now eff row c ends_o sq tos hop ts_p ts_v ts_e H heff hslot hcl hrst hcap
                  have hgen_fl : s_fl.generation = s.generation := by rw [TcpLayerGeneration.flush_row_reset_generation hfl]
                  let row_fl : conn.Conn Bf Rn := { c with incarnation.state := .Closed, owes := false, reset := .None }
                  let ev_fl : CallsEv Msg := .flushAbort t (slotRecordId row c)
                  have heff_fl : eff.val = max s_fl.clock.val (callTime now) := by rw [hfl_clk, heff]; omega
                  have hconf_fl : Tcp.connect_conflicts mem s_fl row ends = ok false := by
                    obtain ⟨bc, hbc, hbc_iff⟩ := TcpLayerTopHandshakeSpecs.connect_conflicts_spec laws.rows s_fl n_cnt (hcnt_fl.trans hcnt_s) row ends
                    cases bc with
                    | false => exact hbc
                    | true =>
                      exfalso
                      obtain ⟨j, rj, hjr, hsj, hft, heq⟩ := hbc_iff.mp rfl
                      obtain ⟨n2, hn2, hj_lt, hrj⟩ := hsj
                      rw [hcnt_fl] at hn2; rw [hrow_fl j] at hrj; simp only [hjr, ↓reduceIte] at hrj
                      obtain ⟨bc0, hbc0, hbc0_iff⟩ := TcpLayerTopHandshakeSpecs.connect_conflicts_spec laws.rows s n_cnt hcnt_s row ends
                      rw [hconf] at hbc0; obtain rfl := ok_inj hbc0
                      exact absurd (hbc0_iff.mpr ⟨j, rj, hjr, ⟨n2, hn2, hj_lt, hrj⟩, hft, heq⟩) (by decide)
                  have href_fl : user.Conn.open_active_refusal row_fl ends = ok none := by
                    simp only [TcpEffect.open_active_refusal_eq, TcpEffect.openActiveRefusal] at href ⊢; simpa [row_fl, hcl] using href
                  have hs_fl_eq : ({ s_fl with clock := eff } : Tcp M Bf Rn Rw Ow) = s_fl := by
                    cases s_fl; simp at hfl_clk; subst hfl_clk; rfl
                  obtain ⟨g, row', back, ev, hg, hmut, hoa, event, hPlus'', hfw⟩ :=
                    step_fresh_open_active_plus (s_in := s_fl) now eff row la lp ra rp net data row_fl
                      hPlus_fl heff_fl (by rw [hs_fl_eq]; exact TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s_fl)
                      hnet (TcpLayerTopHandshakeOpen.v6Device_of_admits hadm hnet) hslot_fl rfl rfl (by rw [hgen_fl]; exact hgen) hrep0 hconf_fl href_fl hpos
                  let s'' : Tcp M Bf Rn Rw Ow := { s_fl with rows := back (some row'), generation := g }
                  have hclk_eq_fl : r.clock (l ++ [ev_fl]) now = t := by
                    have hlat_fl : r.latest (l ++ [ev_fl]) = t :=
                      TcpLayerTopHandshakeStatusSet.latest_append_eq_clock l ev_fl now rfl
                    change max (callTime now) (r.latest (l ++ [ev_fl])) = max (callTime now) (r.latest l)
                    rw [hlat_fl]; change max (callTime now) (max (callTime now) (r.latest l)) = max (callTime now) (r.latest l); omega
                  rw [hclk_eq_fl] at event hfw
                  have hev_t : ev.time = some t := by rw [event]; rfl
                  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) =
                      ok ((.Named { row := row, generation := g }, []), s'') :=
                    TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
                      simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
                      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
                      have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
                      have hrow1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows row = ok (some c) := ho
                      rw [hs1, H.clock_inv.device_mtu_eq]; simp only [TcpEffect.Tcp.host_open_active_eq]
                      rw [hnet, bind_ok]; dsimp only
                      rw [hends, hrow1, bind_ok]; dsimp only
                      simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
                      rw [hconf1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [show c.incarnation.state = .Closed from hcl]
                      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                      rw [hc_cl_eq, href, bind_ok]; dsimp only
                      rw [hreus1, bind_ok]; simp only [↓reduceIte]
                      rw [howed1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
                      simp only [hzero, hport, ↓reduceIte]
                      rw [hfl, bind_ok, hg, bind_ok, hmut, bind_ok]
                      simp only [uncurry_apply_pair]
                      rw [TcpEffect.open_active_on_device_eq, hoa, bind_ok]
                      simp only [bind_ok, uncurry_apply_pair]
                      rfl)
                  have hPlus_comb : TcpTopInvPlus mem laws config key cookieKey deviceMtu s'' (l ++ [ev_fl, ev])
                      (h ++ [.above (.call (.OpenActive row la lp ra rp, data)),
                             .up (.answer (.Named { row := row, generation := g }, []))]) := by
                    simpa [List.append_assoc] using hPlus''
                  have hAt : r.At t [ev_fl, ev] := fun e he' t' ht' => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
                    rcases he' with rfl | rfl
                    · simp [r, Rfc.time, tcpHostForm, HostCalls.form, ev_fl, CallsEv.time] at ht'; exact ht'.symm
                    · change e.time = some t' at ht'; rw [hev_t] at ht'; exact (Option.some.inj ht').symm
                  have hOT : OnTime r l [ev_fl, ev] t t := fun recoverable => by
                    simpa [List.append_assoc] using hfw (hOT_fl recoverable)
                  exact .intro hcall (by simp only [openActiveSteps, resetSteps, rowAt_of_read ho, hrst, event]; rfl)
                    hPlus_comb hAt hOT

end OpenCalls

#print axioms call_open_active_plus

end TcpLayerTopRowsInvPlusHost
