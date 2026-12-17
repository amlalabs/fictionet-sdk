import TcpLayer.Inv.TopInv.RowDefs.RowMatchesIncDef

/-! # The row <-> incarnation refinement map `RowMatchesInc` and its `syn_ack_ts_*` clauses across steps -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopInv


section InvalidAckSyncHelpers
variable {Bf Rn : Type}

/-- The native pacing test agrees with the RFC log observer for a synchronized row. -/
theorem invalidAckWithinPace_eq_paced_raw {row : conn.Conn Bf Rn}
    {a : Agreed} {p : List Event} {t : Nat}
    (hsync : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu key) a p with
      | none => row.incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some u => row.incarnation.recv_cold.invalid_ack_at.val = u)
    (hnow : row.now.val < seq.FAR.val)
    (rb : Usize) (key : Std.Array U8 32#usize) (ht : t = row.now.val) :
    TcpEffect.invalidAckWithinPace row =
      TcpProtoSpec.invalidAckPaced (tcpLocalConfigOf rb deviceMtu key) a p t := by
  have h := hsync rb key
  unfold TcpEffect.invalidAckWithinPace TcpProtoSpec.invalidAckPaced
  have hcfg : (tcpLocalConfigOf rb deviceMtu key).invalidAckPaceMs = some 500 := rfl
  rw [hcfg, conn.INVALID_RATELIMIT_MS_val, ht]
  cases hat : TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu key) a p with
  | none =>
    rw [hat] at h
    rw [h]
    simp [Nat.not_le.mpr hnow]
  | some u =>
    rw [hat] at h
    rw [h]
    by_cases hle : u ≤ row.now.val <;> by_cases hlt : row.now.val - u < 500 <;> simp [hle, hlt]

/-- When `invalid_ack_sync` holds and the row's clock is below `FAR`, the native
500 ms pacing check agrees with `TcpProtoSpec.invalidAckPaced`. -/
theorem invalidAckWithinPace_eq_paced {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hsync : HasFourTuple row.state →
      ∀ (rb : Usize) (key : Std.Array U8 32#usize),
        match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu key) inc.agreed inc.proto with
        | none => row.incarnation.recv_cold.invalid_ack_at = seq.FAR
        | some t => row.incarnation.recv_cold.invalid_ack_at.val = t)
    (four : HasFourTuple row.state) (hnow : row.now.val < seq.FAR.val)
    (rb : Usize) (key : Std.Array U8 32#usize) {t : Nat} (ht : t = row.now.val) :
    TcpEffect.invalidAckWithinPace row =
      TcpProtoSpec.invalidAckPaced (tcpLocalConfigOf rb deviceMtu key) inc.agreed inc.proto t := by
  exact invalidAckWithinPace_eq_paced_raw (hsync four) hnow rb key ht

/-- `invalid_ack_sync` across any arrival appended directly to `inc.proto`. -/
theorem invalidAckSync_snoc_received_proto {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx}
    (hsync : HasFourTuple row.state →
      ∀ (rb : Usize) (key : Std.Array U8 32#usize),
        match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu key) inc.agreed inc.proto with
        | none => row.incarnation.recv_cold.invalid_ack_at = seq.FAR
        | some t => row.incarnation.recv_cold.invalid_ack_at.val = t)
    (four : HasFourTuple row.state)
    (hnow : row.now.val < seq.FAR.val) (ht : x.t = row.now.val)
    (hat : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      row'.incarnation.recv_cold.invalid_ack_at =
        if TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu key) inc.agreed inc.proto x &&
            !TcpEffect.invalidAckWithinPace row then
          row.now
        else row.incarnation.recv_cold.invalid_ack_at) :
    ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu key) inc.agreed (inc.proto ++ [.received x]) with
      | none => row'.incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some t => row'.incarnation.recv_cold.invalid_ack_at.val = t := by
  intro rb key
  have hprev := hsync four rb key
  cases hel : TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu key) inc.agreed inc.proto x
  · have hat' := hat rb key
    rw [hel, Bool.false_and] at hat'
    simp only [Bool.false_eq_true, ↓reduceIte] at hat'
    rw [hat', TcpProtoSpec.invalidAckAt_snoc _ _ 500 rfl]
    simp only [TcpProtoSpec.invalidAckAtStep, hel, Bool.false_eq_true, ↓reduceIte]
    exact hprev
  · have hat' := hat rb key
    rw [hel, Bool.true_and] at hat'
    have hat'' : row'.incarnation.recv_cold.invalid_ack_at =
        if TcpEffect.invalidAckWithinPace row then row.incarnation.recv_cold.invalid_ack_at else row.now := by
      rw [hat']
      cases TcpEffect.invalidAckWithinPace row <;> rfl
    rw [hat'', TcpProtoSpec.invalidAckAt_snoc _ _ 500 rfl]
    simp only [TcpProtoSpec.invalidAckAtStep, hel, ↓reduceIte]
    have hp := invalidAckWithinPace_eq_paced hsync four hnow rb key ht
    unfold TcpProtoSpec.invalidAckPaced at hp
    have config : (tcpLocalConfigOf rb deviceMtu key).invalidAckPaceMs = some 500 := rfl
    rw [config] at hp
    cases hpre : TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu key) inc.agreed inc.proto with
    | none =>
      simp [hpre] at hp
      simp [hp, ht]
    | some u =>
      rw [hpre] at hprev
      simp only [hpre] at hp
      rw [hp]
      by_cases hcond : (decide (u ≤ x.t) && decide (x.t - u < 500)) = true
      · simp only [hcond, ↓reduceIte]
        exact hprev
      · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]
        exact ht.symm

/-- `invalid_ack_sync` for a non-receive event appended to `inc.proto` with
unchanged `invalid_ack_at`. -/
theorem invalidAckSync_of_nonReceived {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {e : TcpProtoSpec.Event}
    (hsync : HasFourTuple row.state →
      ∀ (rb : Usize) (key : Std.Array U8 32#usize),
        match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu key) inc.agreed inc.proto with
        | none => row.incarnation.recv_cold.invalid_ack_at = seq.FAR
        | some t => row.incarnation.recv_cold.invalid_ack_at.val = t)
    (hfour : HasFourTuple row'.state → HasFourTuple row.state)
    (hat : row'.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at)
    (hag : inc'.agreed = inc.agreed) (hproto : inc'.proto = inc.proto ++ [e])
    (hne : ∀ x, e ≠ .received x) :
    HasFourTuple row'.state →
      ∀ (rb : Usize) (key : Std.Array U8 32#usize),
        match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu key) inc'.agreed inc'.proto with
        | none => row'.incarnation.recv_cold.invalid_ack_at = seq.FAR
        | some t => row'.incarnation.recv_cold.invalid_ack_at.val = t := by
  intro four' rb key
  rw [hag, hproto, hat, TcpProtoSpec.invalidAckAt_snoc_nonReceived _ _ _ _ hne]
  exact hsync (hfour four') rb key

/-- When no peer SYN has been processed yet (`peerSyn p = none`), no prefix is in
`synReceived` or `synchronized`, so `invalidAckAt` is `none`. -/
theorem invalidAckAt_of_peerSyn_none (cfg : LocalConfig) (a : Agreed) (p : List Event)
    (h : TcpProtoSpec.peerSyn p = none) :
    TcpProtoSpec.invalidAckAt cfg a p = none := by
  induction p using List.reverseRecOn with
  | nil => exact TcpProtoSpec.invalidAckAt_nil cfg a
  | append_singleton init e ih =>
    have hinit : TcpProtoSpec.peerSyn init = none := by
      unfold TcpProtoSpec.peerSyn at h ⊢
      have hr : TcpProtoSpec.rxs (init ++ [e]) = TcpProtoSpec.rxs init ++ TcpProtoSpec.rxs [e] := by
        simp [TcpProtoSpec.rxs, List.filterMap_append]
      rw [hr, List.find?_append] at h
      cases hf : (TcpProtoSpec.rxs init).find? (fun r => r.seg.isSyn && r.d.action == .process) with
      | none => rfl
      | some v => rw [hf] at h; cases h
    cases hpace : cfg.invalidAckPaceMs with
    | none => unfold TcpProtoSpec.invalidAckAt; rw [hpace]
    | some pace =>
      rw [TcpProtoSpec.invalidAckAt_snoc cfg a pace hpace, ih hinit]
      cases e with
      | received x =>
        have hph : TcpProtoSpec.phase a init ≠ .synReceived ∧ TcpProtoSpec.phase a init ≠ .synchronized := by
          unfold TcpProtoSpec.phase TcpProtoSpec.established
          rw [hinit]
          simp only [Option.isSome_none, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          split <;> exact ⟨by decide, by decide⟩
        unfold TcpProtoSpec.invalidAckAtStep TcpProtoSpec.invalidAckPaceEligible
        have h1 : (TcpProtoSpec.phase a init == .synReceived || TcpProtoSpec.phase a init == .synchronized) = false := by
          cases hph0 : TcpProtoSpec.phase a init with
          | start | synSent => rfl
          | synReceived => exact absurd hph0 hph.1
          | synchronized => exact absurd hph0 hph.2
        simp [h1]
      | _ => rfl

/-- One event appended after a prefix with `peerSyn p = none` still leaves
`invalidAckAt` at `none`. -/
theorem invalidAckAt_snoc_of_peerSyn_none (cfg : LocalConfig) (a : Agreed) (p : List Event)
    (e : Event) (h : TcpProtoSpec.peerSyn p = none) :
    TcpProtoSpec.invalidAckAt cfg a (p ++ [e]) = none := by
  cases hpace : cfg.invalidAckPaceMs with
  | none => unfold TcpProtoSpec.invalidAckAt; rw [hpace]
  | some pace =>
    rw [TcpProtoSpec.invalidAckAt_snoc cfg a pace hpace, invalidAckAt_of_peerSyn_none cfg a p h]
    cases e with
    | received x =>
      have hph : TcpProtoSpec.phase a p ≠ .synReceived ∧ TcpProtoSpec.phase a p ≠ .synchronized := by
        unfold TcpProtoSpec.phase TcpProtoSpec.established
        rw [h]
        simp only [Option.isSome_none, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        split <;> exact ⟨by decide, by decide⟩
      unfold TcpProtoSpec.invalidAckAtStep TcpProtoSpec.invalidAckPaceEligible
      have h1 : (TcpProtoSpec.phase a p == .synReceived || TcpProtoSpec.phase a p == .synchronized) = false := by
        cases hph0 : TcpProtoSpec.phase a p with
        | start | synSent => rfl
        | synReceived => exact absurd hph0 hph.1
        | synchronized => exact absurd hph0 hph.2
      simp [h1]
    | _ => rfl

/-- Before processing a peer SYN, an arrival and a change of agreement both leave the pacing timestamp empty. -/
theorem invalidAckAt_snoc_agreed_of_peerSyn_none (cfg : LocalConfig) (a a' : Agreed)
    (p : List Event) (e : Event) (h : TcpProtoSpec.peerSyn p = none) :
    TcpProtoSpec.invalidAckAt cfg a' (p ++ [e]) = TcpProtoSpec.invalidAckAt cfg a p :=
  (invalidAckAt_snoc_of_peerSyn_none cfg a' p e h).trans
    (invalidAckAt_of_peerSyn_none cfg a p h).symm

/-- `invalidAckAt` of a single received segment (before any peer SYN was
processed) is `none`. -/
theorem invalidAckAt_singleton_received (cfg : LocalConfig) (a : Agreed) (x : Rx) :
    TcpProtoSpec.invalidAckAt cfg a [.received x] = none := by
  cases hpace : cfg.invalidAckPaceMs with
  | none => unfold TcpProtoSpec.invalidAckAt; rw [hpace]
  | some pace =>
    rw [show ([.received x] : List Event) = [] ++ [.received x] from rfl,
      TcpProtoSpec.invalidAckAt_snoc cfg a pace hpace, TcpProtoSpec.invalidAckAt_nil]
    simp [TcpProtoSpec.invalidAckAtStep, TcpProtoSpec.invalidAckPaceEligible,
      TcpProtoSpec.phase, TcpProtoSpec.established, TcpProtoSpec.peerSyn, TcpProtoSpec.rxs,
      TcpProtoSpec.ourSyns, TcpProtoSpec.txs]

/-- Appending events that contain no `.received` leaves `invalidAckAt` unchanged. -/
theorem invalidAckAt_append_nonReceived (cfg : LocalConfig) (a : Agreed)
    (p es : List Event) (hne : ∀ e ∈ es, ∀ x, e ≠ .received x) :
    TcpProtoSpec.invalidAckAt cfg a (p ++ es) = TcpProtoSpec.invalidAckAt cfg a p := by
  induction es generalizing p with
  | nil => simp
  | cons e tl ih =>
    rw [show p ++ e :: tl = (p ++ [e]) ++ tl by simp,
      ih (p ++ [e]) (fun e' he' => hne e' (List.mem_cons_of_mem e he')),
      TcpProtoSpec.invalidAckAt_snoc_nonReceived cfg a p e (hne e (List.mem_cons_self ..))]

/-- A processed arrival (`action = .process`) is not pacing-eligible, except an empty segment
past a closed window (`zeroWindowEmptyAck`). -/
theorem invalidAckPaceEligible_of_process (cfg : LocalConfig) (a : Agreed) (p : List Event)
    (x : Rx) (hproc : x.d.action = .process) (taken : zeroWindowEmptyAck x = false) :
    TcpProtoSpec.invalidAckPaceEligible cfg a p x = false := by
  unfold TcpProtoSpec.invalidAckPaceEligible
  simp [hproc, taken]

/-- Appending a processed arrival, not an empty segment past a closed window, and
non-received reactions leaves `invalidAckAt` unchanged. -/
theorem invalidAckAt_append_process_nonReceived (cfg : LocalConfig) (a : Agreed)
    (p es : List Event) (x : Rx) (hproc : x.d.action = .process)
    (taken : zeroWindowEmptyAck x = false)
    (hne : ∀ e ∈ es, ∀ y, e ≠ .received y) :
    TcpProtoSpec.invalidAckAt cfg a (p ++ [.received x] ++ es) = TcpProtoSpec.invalidAckAt cfg a p := by
  have h1 := invalidAckAt_append_nonReceived cfg a (p ++ [.received x]) es hne
  rw [h1]
  cases hpace : cfg.invalidAckPaceMs with
  | none => simp [TcpProtoSpec.invalidAckAt, hpace]
  | some pace =>
    rw [TcpProtoSpec.invalidAckAt_snoc cfg a pace hpace]
    simp [TcpProtoSpec.invalidAckAtStep, invalidAckPaceEligible_of_process cfg a p x hproc taken]

end InvalidAckSyncHelpers

end TcpLayerTopInv
