import TcpLayerTopHandshakeConnOps
import TcpLayerTopHandshakeUserTrace
import TcpLayerTopHandshakeHostLog

/-! # Phase 1 (`Handshake`): `CallObl` for `TcpHostCall.Status` and `TcpHostCall.Set`

Implements two of the five `Phase1Handshake` obligations (parameterized by the
shared `Recoverable` lemma from `TcpLayerTopRecoverable`):
* `call_status`: refused (`call_status_refused`) + live (`host_status_spec` +
  `UserTrace` + `HostLog.hostReads_snoc_existing_conn`).
* `call_set`: refused (`call_set_refused`) + live implementation-local settings
  (`CallsEv.localSetting`) + live RFC-visible settings (`UserTrace` +
  `HostLog.hostReads_snoc_existing_conn`).
-/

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
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeHostLog

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeStatusSet

open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

/-! ## Pure trace & `IncReopens` helpers for appending `.entry (.user t c)` -/

theorem entries_snoc_entry {M : Type} (xs : List (Ev M)) (e : Entry M) :
    entries (xs ++ [.entry e]) = entries xs ++ [e] := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases x <;> simp [entries, ih]

theorem proj_entries_snoc_user {M : Type} (xs : List (Ev M)) (t : Nat) (c : UserCall) :
    proj (entries (xs ++ [.entry (.user t c)])) = proj (entries xs) := by
  rw [entries_snoc_entry, proj_snoc_user]

theorem lastCall_snoc_some {M α : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall)
    (f : UserCall → Option α) (v : α) (hf : f c = some v) :
    lastCall (tr ++ [.user t c]) f = some v := by
  simp [lastCall, hf]

theorem lastCall_snoc_none {M α : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall)
    (f : UserCall → Option α) (hf : f c = none) :
    lastCall (tr ++ [.user t c]) f = lastCall tr f := by
  simp [lastCall, hf]

theorem listens_snoc_status_or_setting {M : Type} (xs : List (Ev M)) (t : Nat) (c : UserCall)
    (hc : IsStatusOrSetting c) :
    listens (xs ++ [.entry (.user t c)]) = listens xs := by
  unfold listens
  rw [entries_snoc_entry]
  have hf : (match c with | .openPassive _ => some true | .openActive .. => some false | _ => none) = none := by
    cases c <;> simp [IsStatusOrSetting] at hc <;> rfl
  rw [lastCall_snoc_none _ t c _ hf]

theorem listening_snoc_status_or_setting {M : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall)
    (hc : IsStatusOrSetting c) :
    listening (tr ++ [.user t c]) = listening tr := by
  unfold listening
  have hf : (match c with | .openPassive _ => some true | .openActive .. => some false | _ => none) = none := by
    cases c <;> simp [IsStatusOrSetting] at hc <;> rfl
  rw [lastCall_snoc_none _ t c _ hf, proj_snoc_user]

theorem openedPassively_snoc_status_or_setting {M : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall)
    (hc : IsStatusOrSetting c) :
    openedPassively (tr ++ [.user t c]) = openedPassively tr := by
  unfold openedPassively
  have hf : (match c with | .openPassive _ => some true | .openActive .. => some false | _ => none) = none := by
    cases c <;> simp [IsStatusOrSetting] at hc <;> rfl
  rw [lastCall_snoc_none _ t c _ hf]

theorem connectionLive_of_listening {M : Type} (a : Agreed) (tr : List (Entry M)) (reopened : Bool)
    (hl : listening tr = true) :
    connectionLive a tr reopened = true := by
  unfold listening at hl
  simp only [Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨⟨⟨hlast, hne⟩, -⟩, -⟩ := hl
  have hopen : tr.any Entry.openCall = true := by
    unfold lastCall at hlast
    have hmem : true ∈ tr.reverse.filterMap (fun e => match e with
        | .user _ c => (fun c => match c with
            | .openPassive _ => some true
            | .openActive .. => some false
            | _ => none) c
        | _ => none) := List.mem_of_head? hlast
    obtain ⟨e, he_rev, hfe⟩ := List.mem_filterMap.mp hmem
    have he : e ∈ tr := List.mem_reverse.mp he_rev
    rw [List.any_eq_true]
    refine ⟨e, he, ?_⟩
    cases e with
    | user _ uc =>
      cases uc <;> simp [Entry.openCall] at hfe ⊢
    | _ => simp at hfe
  unfold connectionLive
  simp [hopen, hne]

theorem connectionLive_snoc_status_or_setting {M : Type} (a : Agreed) (tr : List (Entry M))
    (reopened : Bool) (t : Nat) (c : UserCall) (hc : IsStatusOrSetting c) :
    connectionLive a (tr ++ [Entry.user t c]) reopened = connectionLive a tr reopened := by
  unfold connectionLive
  have hno : Entry.openCall (Entry.user t c : Entry M) = false := by
    cases c <;> simp [IsStatusOrSetting] at hc <;> rfl
  simp [List.any_append, hno, proj_snoc_user]

theorem any_closeCall_snoc_status_or_setting {M : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall)
    (hc : IsStatusOrSetting c) :
    (tr ++ [Entry.user t c]).any Entry.closeCall = tr.any Entry.closeCall := by
  have hnc : Entry.closeCall (Entry.user t c : Entry M) = false := by
    cases c <;> simp [IsStatusOrSetting] at hc <;> rfl
  simp [List.any_append, hnc]

theorem sendStream_snoc_status_or_setting {M : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall)
    (hc : IsStatusOrSetting c) :
    sendStream (tr ++ [Entry.user t c]) = sendStream tr := by
  cases c <;> simp [IsStatusOrSetting] at hc <;> simp [sendStream, List.filterMap_append]

theorem receivedStream_snoc_status_or_setting {M : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall)
    (hc : IsStatusOrSetting c) :
    receivedStream (tr ++ [Entry.user t c]) = receivedStream tr := by
  cases c <;> simp [IsStatusOrSetting] at hc <;> simp [receivedStream, List.filterMap_append]

theorem written_snoc_status_or_setting {M : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall)
    (hc : IsStatusOrSetting c) :
    written (tr ++ [Entry.user t c]) = written tr := by
  simp [written, sendStream_snoc_status_or_setting tr t c hc]

theorem sentNew_snoc_status_or_setting {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) (c : UserCall) :
    sentNew a (tr ++ [Entry.user t c]) = sentNew a tr := by
  unfold sentNew
  rw [prefixes_snoc, List.map_append]
  simp

private theorem proj_entries_resumedOwn_snoc_user {M : Type} (rest : List (Conn M)) (c : Conn M)
    (t : Nat) (u : UserCall) :
    proj (entries (resumedOwn (rest ++ [{ c with own := c.own ++ [.entry (.user t u)] }]))) =
      proj (entries (resumedOwn (rest ++ [c]))) := by
  cases rest with
  | nil =>
    by_cases h : c.start = .resumed <;> simp [resumedOwn, h, proj_entries_snoc_user]
  | cons a ds => rfl

theorem incReopens_snoc_last_user {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    (init : List (Inc M)) (inc : Inc M) (t : Nat) (u : UserCall)
    (h : IncReopens cfgOf secret tolPpm (init ++ [inc])) :
    IncReopens cfgOf secret tolPpm (init ++ [{ inc with own := inc.own ++ [.entry (.user t u)] }]) := by
  let inc' : Inc M := { inc with own := inc.own ++ [.entry (.user t u)] }
  have hproto : inc'.proto = inc.proto := by
    show proj (entries (inc.carried ++ (inc.own ++ [.entry (.user t u)]))) =
         proj (entries (inc.carried ++ inc.own))
    rw [← List.append_assoc, proj_entries_snoc_user]
  induction init with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, IncReopens] at h ⊢
      refine ⟨fun hre net hnet => ?_, trivial⟩
      have h0 := h.1 hre net hnet
      simpa [inc', hproto] using h0
    | cons b ds =>
      simp only [List.cons_append, IncReopens] at h ⊢
      refine ⟨fun hre net hnet => ?_, ih h.2⟩
      have h0 := h.1 hre net hnet
      have hres := proj_entries_resumedOwn_snoc_user (ds.map Inc.toConn) inc.toConn t u
      rw [List.map_append, List.map_singleton] at h0 ⊢
      simpa [inc', Inc.toConn, hres] using h0

theorem ackDeferredBelow_append_left {M : Type} {l es : List (CallsEv M)} {nm : Nat} {rx : Rx}
    (h : AckDeferredBelow l nm rx) : AckDeferredBelow (l ++ es) nm rx := by
  rcases h with ⟨td, hmem, h1, h2⟩
  exact ⟨td, List.mem_append_left _ hmem, h1, h2⟩

theorem ackDeadlinesOkCalls_append_left {M : Type} {l es : List (CallsEv M)} {nm : Nat}
    {a : Agreed} {tr : List Event}
    (h : AckDeadlinesOkCalls l nm a tr) : AckDeadlinesOkCalls (l ++ es) nm a tr := fun i j r hij hi hna hj =>
  (h i j r hij hi hna hj).imp id ackDeferredBelow_append_left

theorem finishedAckOkCalls_append_left {M : Type} {l es : List (CallsEv M)} {nm : Nat}
    {a : Agreed} {tr : List Event}
    (h : FinishedAckOkCalls l nm a tr) : FinishedAckOkCalls (l ++ es) nm a tr := fun i r hi hna =>
  match h i r hi hna with
  | Or.inl ⟨k, tx, hik, hk, hcond, hacks⟩ =>
    Or.inl ⟨k, tx, hik, hk, hcond.imp id ackDeferredBelow_append_left, hacks⟩
  | Or.inr ⟨k, e, hik, hk, hcond, hend⟩ =>
    Or.inr ⟨k, e, hik, hk, hcond.imp id ackDeferredBelow_append_left, hend⟩

theorem latest_append_eq_clock {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    (l : List (CallsEv Msg)) (ev : CallsEv Msg) (now : U64)
    (ht : ev.time = some ((tcpHostForm receiveBytes key).clock l now)) :
    (tcpHostForm receiveBytes key).latest (l ++ [ev]) =
      (tcpHostForm receiveBytes key).clock l now := by
  let r := tcpHostForm receiveBytes key
  have hlat_app : ∀ (a b : List (CallsEv Msg)), r.latest (a ++ b) = max (r.latest a) (r.latest b) := by
    intro a b
    induction a with
    | nil => simp [Rfc.latest]
    | cons x rest ih => simp only [List.cons_append, Rfc.latest, ih, Nat.max_assoc]
  rw [hlat_app]
  have hsing : r.latest [ev] = r.clock l now := by
    have hte : r.time ev = some (r.clock l now) := ht
    simp only [Rfc.latest, hte, Option.getD_some, Nat.max_zero]
  rw [hsing]
  exact Nat.max_eq_right (Nat.le_max_right now.val (r.latest l))

private theorem mem_entries_time {M : Type} : ∀ (xs : List (Ev M)) (e : Entry M),
    e ∈ entries xs → ∃ x ∈ xs, x.time = some e.time
  | [], _, h => by simp [entries] at h
  | .entry ent :: rest, e, h => by
    simp only [entries, List.mem_cons] at h
    rcases h with rfl | hr
    · exact ⟨.entry e, List.mem_cons_self, rfl⟩
    · obtain ⟨x, hx, hxt⟩ := mem_entries_time rest e hr
      exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩
  | .dropped _ _ _ :: rest, e, h => by
    simp only [entries] at h
    obtain ⟨x, hx, hxt⟩ := mem_entries_time rest e h
    exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩
  | .reset t0 s0 e0 :: rest, e, h => by
    simp only [entries, List.mem_cons] at h
    rcases h with rfl | hr
    · exact ⟨.reset t0 s0 e0, List.mem_cons_self, rfl⟩
    · obtain ⟨x, hx, hxt⟩ := mem_entries_time rest e hr
      exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩

private theorem mem_proj_time {M : Type} : ∀ (tr : List (Entry M)) (ev : Event),
    ev ∈ proj tr → ∃ e ∈ tr, e.time = ev.time
  | [], _, h => by simp [proj] at h
  | e :: rest, ev, h => by
    simp only [proj, List.filterMap_cons] at h
    cases he : e.event? with
    | none =>
      rw [he] at h
      obtain ⟨e', he', ht⟩ := mem_proj_time rest ev h
      exact ⟨e', List.mem_cons_of_mem _ he', ht⟩
    | some ev0 =>
      rw [he] at h
      rcases List.mem_cons.mp h with rfl | hr
      · refine ⟨e, List.mem_cons_self, ?_⟩
        cases e <;> simp [Entry.event?] at he <;> subst he <;> rfl
      · obtain ⟨e', he', ht⟩ := mem_proj_time rest ev hr
        exact ⟨e', List.mem_cons_of_mem _ he', ht⟩

private theorem mem_inc_entries_time_le {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs)
    {nm : Nat} {inc : Inc M} {t : Nat}
    (hmem : nm ∈ names log) (hinc : inc ∈ cs nm)
    (ht : ∀ e ∈ log, ∀ ta, e.time = some ta → ta ≤ t) :
    ∀ e ∈ entries inc.log, e.time ≤ t := by
  have hrec := hreads.1 nm hmem
  have hflat : (cs nm |>.map fun c => c.own).flatten = (subLog nm log).map Tagged.ev :=
    hrec.2.2.2.2.2.1.symm
  have hown_le : ∀ c ∈ cs nm, ∀ x ∈ c.own, ∀ ta, x.time = some ta → ta ≤ t := by
    intro c hc x hx ta hta
    have hx_flat : x ∈ (cs nm |>.map fun c => c.own).flatten :=
      List.mem_flatten.mpr ⟨c.own, List.mem_map.mpr ⟨c, hc, rfl⟩, hx⟩
    rw [hflat] at hx_flat
    obtain ⟨tg, htg, rfl⟩ := List.mem_map.mp hx_flat
    exact ht (.conn nm tg) (mem_conn_of_mem_subLog htg) ta (by simpa [HostEv.time] using hta)
  have hcar_le : ∀ (cs0 : List (Inc M)) (before : Option (Conn M)),
      (∀ b, before = some b → ∀ x ∈ b.log, ∀ ta, x.time = some ta → ta ≤ t) →
      Linked before (cs0.map Inc.toConn) →
      IncReopens cfgOf secret tolPpm cs0 →
      (∀ c ∈ cs0, c.Ok cfgOf secret tolPpm cfg) →
      (∀ c ∈ cs0, ∀ x ∈ c.own, ∀ ta, x.time = some ta → ta ≤ t) →
      (∀ a rest, cs0 = a :: rest → ∀ x ∈ a.carried, ∀ ta, x.time = some ta → ta ≤ t) →
      ∀ c ∈ cs0, ∀ x ∈ c.log, ∀ ta, x.time = some ta → ta ≤ t := by
    intro cs0
    induction cs0 with
    | nil => intro _ _ _ _ _ _ _ _ hc; cases hc
    | cons a rest ih =>
      intro before hbef hlink hreop hok hown ha_car c hc x hx ta hta
      have ha_all : ∀ y ∈ a.log, ∀ tb, y.time = some tb → tb ≤ t := by
        intro y hy tb htb
        rcases List.mem_append.mp hy with h1 | h2
        · exact ha_car a rest rfl y h1 tb htb
        · exact hown a List.mem_cons_self y h2 tb htb
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact ha_all x hx ta hta
      · cases rest with
        | nil => cases hrest
        | cons d ds =>
          simp only [List.map_cons, Linked] at hlink
          simp only [IncReopens] at hreop
          have hd_car : ∀ y ∈ d.carried, ∀ tb, y.time = some tb → tb ≤ t := by
            obtain ⟨-, -, hfol⟩ := hlink.1
            cases hst : d.start with
            | fresh =>
              rw [hst] at hfol; intro y hy; rw [hfol] at hy; cases hy
            | listen =>
              rw [hst] at hfol; intro y hy tb htb
              rw [hfol] at hy
              exact ha_all y (List.mem_of_mem_take hy) tb htb
            | resumed =>
              rw [hst] at hfol; obtain ⟨b, hbeq, hdrop, -⟩ := hfol
              intro y hy tb htb
              rw [hdrop] at hy
              exact hbef b hbeq y (List.mem_of_mem_dropLast hy) tb htb
            | reopened =>
              rw [hst] at hfol
              obtain ⟨x0, y0, m0, -, hd_eq⟩ := hfol
              intro y hy tb htb
              rw [hd_eq, List.mem_singleton] at hy; subst hy
              obtain ⟨net, hnet, -, -⟩ := hok a List.mem_cons_self
              have hre := hreop.1 hst net hnet
              obtain ⟨x1, y1, tail, hx1_last, -, hd_proto, hy1_t, -, -⟩ := hre.2.2.1
              have hy0_eq : y1 = y0 := by
                have hdp : d.proto = .received y0 :: proj (entries d.own) := by
                  show proj (entries (d.carried ++ d.own)) = _
                  rw [hd_eq]; simp [entries, proj, Entry.event?]
                rw [hdp] at hd_proto
                exact Event.received.inj (List.cons.inj hd_proto).1.symm
              subst hy0_eq
              have hx1_mem : Event.received x1 ∈ a.proto := List.mem_of_getLast? hx1_last
              obtain ⟨e1, he1, he1_t⟩ := mem_proj_time (entries a.log) (.received x1) hx1_mem
              obtain ⟨z1, hz1, hz1_t⟩ := mem_entries_time a.log e1 he1
              have htb_eq : tb = y1.t := by
                simp only [Ev.time, Entry.time, Option.some.injEq] at htb; exact htb.symm
              change e1.time = x1.t at he1_t
              rw [htb_eq, hy1_t]
              exact ha_all z1 hz1 x1.t (by rw [← he1_t]; exact hz1_t)
          exact ih (some a.toConn)
            (fun b hb => by cases hb; exact ha_all)
            hlink.2 hreop.2
            (fun u hu => hok u (List.mem_cons_of_mem _ hu))
            (fun u hu => hown u (List.mem_cons_of_mem _ hu))
            (fun u vs huv => by cases huv; exact hd_car)
            c hrest x hx ta hta
  have ha_car0 : ∀ a rest, cs nm = a :: rest → ∀ x ∈ a.carried, ∀ ta, x.time = some ta → ta ≤ t := by
    intro a rest heq x hx
    obtain ⟨c0, r0, hc0, -, hcr⟩ := hrec.1
    rw [heq] at hc0; cases hc0; rw [hcr] at hx; cases hx
  have hall := hcar_le (cs nm) none (fun _ h => by cases h) hrec.2.1 hrec.2.2.2.1 hrec.2.2.2.2.2.2.2.2 hown_le ha_car0 inc hinc
  intro e he
  obtain ⟨x, hx, hxt⟩ := mem_entries_time inc.log e he
  exact hall x hx e.time hxt

/-! ## Exact `arm_idle` postcondition (`IdleEligibleOrUserTimeoutActive` + `t_arm < idle`) -/

private theorem sat_add_val_u64 (a b : U64) :
    (core.num.U64.saturating_add a b).val = min (a.val + b.val) U64.max := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have hmax : UScalar.max UScalarTy.U64 = U64.max := by scalar_tac
  rw [hmax]
  change min U64.max (a.val + b.val) % 2 ^ UScalarTy.U64.numBits = min (a.val + b.val) U64.max
  have hlt : min U64.max (a.val + b.val) < 2 ^ UScalarTy.U64.numBits := by scalar_tac
  rw [Nat.mod_eq_of_lt hlt, Nat.min_comm]

theorem arm_idle_full_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (hka_ms : c.keep_alive_ms = seq.FAR ∨ (1 ≤ c.keep_alive_ms.val ∧ c.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hut_ms : c.user_timeout_ms = seq.FAR ∨ (1 ≤ c.user_timeout_ms.val ∧ c.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hidle_iff : c.idle = conn.Idle.Off ↔ (c.keep_alive_ms = seq.FAR ∧ c.user_timeout_ms = seq.FAR))
    (htimes : HasFourTuple c.state →
      c.keep_alive_from.val ≤ c.now.val ∧ c.outstanding_since.val ≤ c.now.val ∧ c.last_heard.val ≤ c.now.val) :
    ∃ ka ut idle1 w : U64,
      let c' : conn.Conn B E :=
        { c with timers := { c.timers with idle := idle1, wake := w },
                 keep_alive_at := ka, user_timeout_at := ut }
      alive.Conn.arm_idle bR bM eR eM c = ok c' ∧
      idle1.val = min ka.val ut.val ∧
      w.val = min c.timers.retransmit.val (min c.timers.persist.val
                (min c.timers.time_wait.val (min c.timers.ack.val idle1.val))) ∧
      (c.state = .Closed ∨ c.state = .Listen → ka = seq.FAR ∧ ut = seq.FAR ∧ idle1 = seq.FAR) ∧
      (idle1 ≠ seq.FAR → IdleEligibleOrUserTimeoutActive c' ∧
        ∃ t_arm, t_arm ≤ c.now.val ∧ t_arm < idle1.val) := by
  obtain ⟨ka, ut, idle1, w, harm, hmin, hw, hcl⟩ := arm_idle_spec bR bM eR eM c
  refine ⟨ka, ut, idle1, w, harm, hmin, hw, hcl, ?_⟩
  intro hne_idle
  have hfar_val : seq.FAR.val = U64.max := by simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]
  have hka_post : ka ≠ seq.FAR →
      c.keep_alive_ms ≠ seq.FAR ∧ c.keep_alive_owed = conn.KeepAlive.No ∧
      (c.state = .Established ∨ c.state = .CloseWait ∨ c.state = .FinWait2) ∧
      c.send.max = c.send.una ∧
      c.keep_alive_from.val ≤ c.now.val ∧ c.keep_alive_from.val < ka.val := by
    intro hka_ne
    have h1 := harm
    unfold alive.Conn.arm_idle at h1
    cases hst : c.state with
    | Closed | Listen =>
      exact False.elim (hka_ne (hcl (by simp [hst])).1)
    | SynSent | SynReceived | FinWait1 | Closing | LastAck | TimeWait =>
      simp only [hst, bind_ok, uncurry_apply_pair, Bool.false_eq_true, not_false_eq_true,
        decide_true, Bool.or_true, Bool.true_or, ↓reduceIte] at h1
      have hka_eq : ka = seq.FAR := by
        cases hkow : c.keep_alive_owed <;> (
          simp only [hkow, bind_ok, ↓reduceIte, Bool.false_eq_true] at h1
          obtain ⟨d, hd, -, -⟩ := user_timeout_deadline_spec bR bM eR eM _
          rw [hd, bind_ok] at h1
          obtain ⟨m, hm, -⟩ := min64_spec seq.FAR d
          rw [hm, bind_ok] at h1
          obtain ⟨w0, hw0, -⟩ := timers_settle_spec _
          rw [hw0, bind_ok] at h1
          exact (congrArg conn.Conn.keep_alive_at (ok_inj h1)).symm)
      exact False.elim (hka_ne hka_eq)
    | Established | CloseWait | FinWait2 =>
      have hft : HasFourTuple c.state := by simp [HasFourTuple, hst]
      have hst_or : c.state = .Established ∨ c.state = .CloseWait ∨ c.state = .FinWait2 := by simp [hst]
      simp only [hst, bind_ok, uncurry_apply_pair, not_true_eq_false, decide_false, Bool.or_false] at h1
      by_cases hcond : ((c.keep_alive_ms = seq.FAR) || (c.send.max != c.send.una)) = true
      · simp only [hcond, ↓reduceIte] at h1
        have hka_eq : ka = seq.FAR := by
          cases hkow : c.keep_alive_owed <;> (
            simp only [hkow, bind_ok, ↓reduceIte, Bool.false_eq_true] at h1
            obtain ⟨d, hd, -, -⟩ := user_timeout_deadline_spec bR bM eR eM _
            rw [hd, bind_ok] at h1
            obtain ⟨m, hm, -⟩ := min64_spec seq.FAR d
            rw [hm, bind_ok] at h1
            obtain ⟨w0, hw0, -⟩ := timers_settle_spec _
            rw [hw0, bind_ok] at h1
            exact (congrArg conn.Conn.keep_alive_at (ok_inj h1)).symm)
        exact False.elim (hka_ne hka_eq)
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h1
        have hcond' : c.keep_alive_ms ≠ seq.FAR ∧ c.send.max = c.send.una := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_not] at hcond
          exact hcond
        cases hkow : c.keep_alive_owed with
        | Owed =>
          simp only [hkow, bind_ok, ↓reduceIte] at h1
          obtain ⟨d, hd, -, -⟩ := user_timeout_deadline_spec bR bM eR eM _
          rw [hd, bind_ok] at h1
          obtain ⟨m, hm, -⟩ := min64_spec seq.FAR d
          rw [hm, bind_ok] at h1
          obtain ⟨w0, hw0, -⟩ := timers_settle_spec _
          rw [hw0, bind_ok] at h1
          exact False.elim (hka_ne (congrArg conn.Conn.keep_alive_at (ok_inj h1)).symm)
        | No =>
          simp only [hkow, bind_ok, Bool.false_eq_true, ↓reduceIte] at h1
          obtain ⟨d, hd, -, -⟩ := user_timeout_deadline_spec bR bM eR eM _
          rw [hd, bind_ok] at h1
          obtain ⟨m, hm, -⟩ := min64_spec _ d
          rw [hm, bind_ok] at h1
          obtain ⟨w0, hw0, -⟩ := timers_settle_spec _
          rw [hw0, bind_ok] at h1
          have hka_eq : ka = core.num.U64.saturating_add c.keep_alive_from c.keep_alive_ms :=
            (congrArg conn.Conn.keep_alive_at (ok_inj h1)).symm
          have hpos : 1 ≤ c.keep_alive_ms.val := by
            rcases hka_ms with h | h
            · exact False.elim (hcond'.1 h)
            · exact h.1
          have hka_lt : ka.val < U64.max := by
            have hle : ka.val ≤ U64.max := by scalar_tac
            have hne_v : ka.val ≠ seq.FAR.val := fun hv => hka_ne (UScalar.eq_of_val_eq hv)
            omega
          have hval := sat_add_val_u64 c.keep_alive_from c.keep_alive_ms
          rw [← hka_eq] at hval
          exact ⟨hcond'.1, rfl, by simp, hcond'.2, (htimes hft).1, by omega⟩
  have hut_post : ut ≠ seq.FAR →
      c.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c.state ∧
      ¬ (c.send.window = 0#u64 ∧ c.probe_answered = conn.Answered.Yes ∧
         c.state ≠ .SynSent ∧ c.state ≠ .SynReceived) ∧
      (c.send.una.val < c.send.max.val ∨
       (c.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.probes_unanswered.val)) ∧
      ∃ t_ut, t_ut ≤ c.now.val ∧ t_ut < ut.val := by
    intro hut_ne
    have hut_eq : alive.Conn.user_timeout_deadline bR bM eR eM { c with keep_alive_at := ka } = ok ut := by
      have h1 := harm
      unfold alive.Conn.arm_idle at h1
      obtain ⟨⟨s0, _⟩, hs0, h1⟩ := bind_ok_inv h1
      have hs0_eq : s0 = c.state := by
        cases hst : c.state <;> simp [hst] at hs0 <;> exact hs0.1.symm
      subst hs0_eq
      simp only [uncurry_apply_pair] at h1
      obtain ⟨_, _, h1⟩ := bind_ok_inv h1
      obtain ⟨_, _, h1⟩ := bind_ok_inv h1
      obtain ⟨ka1, _, h1⟩ := bind_ok_inv h1
      obtain ⟨d, hd, h1⟩ := bind_ok_inv h1
      obtain ⟨m, hm, h1⟩ := bind_ok_inv h1
      obtain ⟨t, ht, h1⟩ := bind_ok_inv h1
      have hinj := ok_inj h1
      have hka1 : ka1 = ka := congrArg conn.Conn.keep_alive_at hinj
      have hd_eq : d = ut := congrArg conn.Conn.user_timeout_at hinj
      subst hka1; subst hd_eq
      exact hd
    unfold alive.Conn.user_timeout_deadline at hut_eq
    by_cases hfar : c.user_timeout_ms = seq.FAR
    · simp only [hfar, ↓reduceIte] at hut_eq
      exact False.elim (hut_ne (ok_inj hut_eq).symm)
    · simp only [hfar, ↓reduceIte] at hut_eq
      have hpos : 1 ≤ c.user_timeout_ms.val := by
        rcases hut_ms with h | h
        · exact False.elim (hfar h)
        · exact h.1
      have hut_lt : ut.val < U64.max := by
        have hle : ut.val ≤ U64.max := by scalar_tac
        have hne_v : ut.val ≠ seq.FAR.val := fun hv => hut_ne (UScalar.eq_of_val_eq hv)
        omega
      cases hst : c.state with
      | Closed | Listen =>
        simp only [hst, bind_ok, uncurry_apply_pair, ↓reduceIte] at hut_eq
        exact False.elim (hut_ne (ok_inj hut_eq).symm)
      | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
        have hft : HasFourTuple c.state := by simp [HasFourTuple, hst]
        simp only [hst, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hut_eq
        have hns : ¬ (c.send.window = 0#u64 ∧ c.probe_answered = conn.Answered.Yes ∧
            c.state ≠ .SynSent ∧ c.state ≠ .SynReceived) := by
          rintro ⟨hw0, hpa, hns1, hns2⟩
          first
          | exact absurd hst hns1
          | exact absurd hst hns2
          | (simp only [hw0, hpa, bind_ok, decide_true, not_false_eq_true,
               Bool.true_and, Bool.and_true, ↓reduceIte] at hut_eq
             exact hut_ne (ok_inj hut_eq).symm)
        have hbranch :
            (c.send.una.val < c.send.max.val ∧ ut = core.num.U64.saturating_add c.outstanding_since c.user_timeout_ms) ∨
            (c.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.probes_unanswered.val ∧
              ut = core.num.U64.saturating_add c.last_heard c.user_timeout_ms) := by
          cases hpa : c.probe_answered <;> simp only [hpa, bind_ok] at hut_eq <;> (
            split at hut_eq
            · exact False.elim (hut_ne (ok_inj hut_eq).symm)
            · split at hut_eq
              · rename_i hlt
                exact Or.inl ⟨by scalar_tac, (ok_inj hut_eq).symm⟩
              · split at hut_eq
                · rename_i hka2
                  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hka2
                  exact Or.inr ⟨hka2.1, by scalar_tac, (ok_inj hut_eq).symm⟩
                · exact False.elim (hut_ne (ok_inj hut_eq).symm))
        rcases hbranch with ⟨hlt, hu_eq⟩ | ⟨hka_ne, hp2, hu_eq⟩
        · have hval := sat_add_val_u64 c.outstanding_since c.user_timeout_ms
          rw [← hu_eq] at hval
          exact ⟨hfar, by simp [HasFourTuple], fun h => hns (by rw [hst]; exact h), Or.inl hlt,
            c.outstanding_since.val, (htimes hft).2.1, by omega⟩
        · have hval := sat_add_val_u64 c.last_heard c.user_timeout_ms
          rw [← hu_eq] at hval
          exact ⟨hfar, by simp [HasFourTuple], fun h => hns (by rw [hst]; exact h), Or.inr ⟨hka_ne, hp2⟩,
            c.last_heard.val, (htimes hft).2.2, by omega⟩
  have hidle_on : c.idle = conn.Idle.On := by
    cases hid : c.idle with
    | On => rfl
    | Off =>
      obtain ⟨h1, h2⟩ := hidle_iff.mp hid
      exfalso
      apply hne_idle
      apply UScalar.eq_of_val_eq
      rw [hmin]
      have hka_f : ka = seq.FAR := by
        by_contra h; exact (hka_post h).1 h1
      have hut_f : ut = seq.FAR := by
        by_contra h; exact (hut_post h).1 h2
      simp [hka_f, hut_f]
  by_cases hka_ne : ka ≠ seq.FAR
  · obtain ⟨h1, h2, h3, h4, hle_k, hlt_k⟩ := hka_post hka_ne
    refine ⟨⟨hidle_on, Or.inl ⟨hka_ne, h1, h2, h3, h4⟩⟩, ?_⟩
    by_cases hut_ne : ut ≠ seq.FAR
    · obtain ⟨-, -, -, -, t_ut, hle_u, hlt_u⟩ := hut_post hut_ne
      exact ⟨min c.keep_alive_from.val t_ut, Nat.le_trans (Nat.min_le_left _ _) hle_k, by rw [hmin]; omega⟩
    · push Not at hut_ne
      have hka_le : ka.val ≤ ut.val := by rw [hut_ne, hfar_val]; scalar_tac
      exact ⟨c.keep_alive_from.val, hle_k, by rw [hmin, Nat.min_eq_left hka_le]; exact hlt_k⟩
  · push Not at hka_ne
    have hut_ne : ut ≠ seq.FAR := by
      intro hut_f; apply hne_idle; apply UScalar.eq_of_val_eq; rw [hmin, hka_ne, hut_f, Nat.min_self]
    obtain ⟨h1, h2, h3, h4, t_ut, hle_u, hlt_u⟩ := hut_post hut_ne
    have hut_le : ut.val ≤ ka.val := by rw [hka_ne, hfar_val]; scalar_tac
    exact ⟨⟨hidle_on, Or.inr ⟨hut_ne, h1, h2, h3, h4⟩⟩, t_ut, hle_u, by rw [hmin, Nat.min_eq_right hut_le]; exact hlt_u⟩

/-! ## Full invariant-preservation spec for `conn.Conn.apply_setting` -/

structure SettingWf {B E : Type} (c c' : conn.Conn B E) (setting : fictionet_interface_streams.tcp.TcpSetting) : Prop where
  preserves       : SettingPreserves c c'
  reports_urg_rem : c'.reports.urgent_remaining = c.reports.urgent_remaining
  cold_mask_sound : ColdMaskSound c'
  ack_delay_le    : c'.ack_delay_ms.val ≤ 200
  challenge_le    : c'.challenge.count.val ≤ c'.challenge.limit.val
  keep_alive_ms   : c'.keep_alive_ms = seq.FAR ∨ (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4)
  user_timeout_ms : c'.user_timeout_ms = seq.FAR ∨ (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4)
  idle_off_iff    : c'.idle = conn.Idle.Off ↔ (c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR)
  listen_wake     : c'.state = .Listen → c'.timers.wake = seq.FAR
  idle_times_le   : HasFourTuple c'.state →
    c'.keep_alive_from.val ≤ c'.now.val ∧ c'.outstanding_since.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val
  idle_pos_elig   : c'.timers.idle ≠ seq.FAR →
    IdleEligibleOrUserTimeoutActive c' ∧ ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val
  nagle_eq        : c'.nagle = match setting with | .Nagle on => (if on then .On else .Off) | _ => c.nagle
  reports_en_eq   : c'.reports.enabled = match setting with | .Reports on => (if on then .On else .Off) | _ => c.reports.enabled
  tos_eq          : c'.tos = match setting with | .Tos v => v | _ => c.tos
  hop_limit_eq    : c'.hop_limit = match setting with
    | .HopLimit .Default => none
    | .HopLimit (.Set v) => if v = 0#u8 then c.hop_limit else some v
    | _ => c.hop_limit

private theorem start_keeping_wf {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (hcms : ColdMaskSound c)
    (htimes : HasFourTuple c.state →
      c.keep_alive_from.val ≤ c.now.val ∧ c.outstanding_since.val ≤ c.now.val ∧ c.last_heard.val ≤ c.now.val) :
    ∃ c' : conn.Conn B E,
      alive.Conn.start_keeping bR bM eR eM c = ok c' ∧
      c'.state = c.state ∧ c'.now = c.now ∧
      c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
      c'.ack_delay_ms = c.ack_delay_ms ∧ c'.challenge = c.challenge ∧
      c'.nagle = c.nagle ∧ c'.reports = c.reports ∧
      c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧
      c'.timers = c.timers ∧ ColdMaskSound c' ∧
      (HasFourTuple c'.state →
        c'.keep_alive_from.val ≤ c'.now.val ∧ c'.outstanding_since.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val) := by
  unfold alive.Conn.start_keeping alive.Conn.idle_on
  cases hid : c.idle with
  | On =>
    simp only [bind_ok, ↓reduceIte]
    exact ⟨c, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcms, htimes⟩
  | Off =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    split <;>
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcms,
        fun _ => ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩

private theorem settle_idle_wf {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ idl : conn.Idle,
      alive.Conn.settle_idle bR bM eR eM c = ok { c with idle := idl } ∧
      (idl = conn.Idle.Off ↔ (c.keep_alive_ms = seq.FAR ∧ c.user_timeout_ms = seq.FAR)) := by
  have hand_far : (c.keep_alive_ms &&& c.user_timeout_ms) = seq.FAR ↔
      c.keep_alive_ms = seq.FAR ∧ c.user_timeout_ms = seq.FAR := by
    have hfar_all : ∀ k, k < 64 → seq.FAR.bv.getLsbD k = true := by
      intro k hk
      have h1 : (seq.FAR.bv : BitVec 64) = BitVec.allOnes 64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_allOnes]
        change seq.FAR.val = 2 ^ 64 - 1
        simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]
      change (seq.FAR.bv : BitVec 64).getLsbD k = true
      rw [h1, BitVec.getLsbD_allOnes]
      exact decide_eq_true hk
    constructor
    · intro heq
      have hbv : c.keep_alive_ms.bv &&& c.user_timeout_ms.bv = seq.FAR.bv := by
        simpa only [UScalar.bv_and] using congrArg UScalar.bv heq
      refine ⟨UScalar.eq_of_val_eq (congrArg BitVec.toNat ?_),
              UScalar.eq_of_val_eq (congrArg BitVec.toNat ?_)⟩
      · apply BitVec.eq_of_getLsbD_eq; intro k hk
        have hbi := congrArg (fun v => v.getLsbD k) hbv
        rw [BitVec.getLsbD_and, hfar_all k hk, Bool.and_eq_true] at hbi
        rw [hfar_all k hk]; exact hbi.1
      · apply BitVec.eq_of_getLsbD_eq; intro k hk
        have hbi := congrArg (fun v => v.getLsbD k) hbv
        rw [BitVec.getLsbD_and, hfar_all k hk, Bool.and_eq_true] at hbi
        rw [hfar_all k hk]; exact hbi.2
    · rintro ⟨h1, h2⟩; rw [h1, h2]
      apply UScalar.eq_of_val_eq
      apply congrArg BitVec.toNat
      rw [UScalar.bv_and]
      exact BitVec.and_self
  unfold alive.Conn.settle_idle
  simp only [lift, bind_ok]
  by_cases h : (c.keep_alive_ms &&& c.user_timeout_ms) = seq.FAR
  · exact ⟨.Off, by simp only [h, ↓reduceIte], by simp [hand_far.mp h]⟩
  · refine ⟨.On, by simp only [h, ↓reduceIte], ?_⟩
    exact ⟨(fun hc => by cases hc), (fun hp => False.elim (h (hand_far.mpr hp)))⟩

theorem apply_setting_wf {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (setting : fictionet_interface_streams.tcp.TcpSetting)
    (hcms : ColdMaskSound c)
    (hack_le : c.ack_delay_ms.val ≤ 200)
    (hchal_le : c.challenge.count.val ≤ c.challenge.limit.val)
    (hka_ms : c.keep_alive_ms = seq.FAR ∨ (1 ≤ c.keep_alive_ms.val ∧ c.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hut_ms : c.user_timeout_ms = seq.FAR ∨ (1 ≤ c.user_timeout_ms.val ∧ c.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hidle_iff : c.idle = conn.Idle.Off ↔ (c.keep_alive_ms = seq.FAR ∧ c.user_timeout_ms = seq.FAR))
    (hlis_wake : c.state = .Listen → c.timers.wake = seq.FAR)
    (hwake_eq : c.timers.wake.val =
      min c.timers.retransmit.val (min c.timers.ack.val
        (min c.timers.time_wait.val (min c.timers.persist.val c.timers.idle.val))))
    (htimes : HasFourTuple c.state →
      c.keep_alive_from.val ≤ c.now.val ∧ c.outstanding_since.val ≤ c.now.val ∧ c.last_heard.val ≤ c.now.val)
    (hidle_pos : c.timers.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive c ∧ ∃ t_arm, t_arm ≤ c.now.val ∧ t_arm < c.timers.idle.val) :
    ∃ c' : conn.Conn B E,
      conn.Conn.apply_setting bR bM eR eM c setting = ok c' ∧
      SettingWf c c' setting := by
  obtain ⟨c', hset, hpres⟩ := apply_setting_spec bR bM eR eM c setting
  refine ⟨c', hset, ?_⟩
  have hfar_val : seq.FAR.val = U64.max := by simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]
  have hlis_of_wake : c.state = .Listen →
      c.timers.retransmit = seq.FAR ∧ c.timers.persist = seq.FAR ∧
      c.timers.time_wait = seq.FAR ∧ c.timers.ack = seq.FAR := by
    intro hlis
    have hw := hlis_wake hlis
    have hwv : c.timers.wake.val = U64.max := by rw [hw, hfar_val]
    rw [hwv] at hwake_eq
    have h1 : c.timers.retransmit.val ≤ U64.max := by scalar_tac
    have h2 : c.timers.ack.val ≤ U64.max := by scalar_tac
    have h3 : c.timers.time_wait.val ≤ U64.max := by scalar_tac
    have h4 : c.timers.persist.val ≤ U64.max := by scalar_tac
    have h5 : c.timers.idle.val ≤ U64.max := by scalar_tac
    exact ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega),
           UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩
  cases setting with
  | Nagle on =>
    unfold conn.Conn.apply_setting user.Conn.set_nagle at hset
    cases on <;> (
      obtain rfl := ok_inj hset
      exact ⟨hpres, rfl, hcms, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes, hidle_pos, rfl, rfl, rfl, rfl⟩)
  | R2Ms ms =>
    unfold conn.Conn.apply_setting conn.Conn.set_r2 at hset
    obtain rfl := ok_inj hset
    exact ⟨hpres, rfl, hcms, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes, hidle_pos, rfl, rfl, rfl, rfl⟩
  | R1Ms ms =>
    unfold conn.Conn.apply_setting conn.Conn.set_r1 at hset
    obtain rfl := ok_inj hset
    exact ⟨hpres, rfl, hcms, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes, hidle_pos, rfl, rfl, rfl, rfl⟩
  | UserTimeoutMs ms =>
    unfold conn.Conn.apply_setting at hset
    dsimp only at hset
    unfold alive.Conn.set_user_timeout at hset
    obtain ⟨c1, hc1, h1_st, h1_now, h1_ka, _, h1_ad, h1_ch, h1_nag, h1_rep, h1_tos, h1_hl, h1_tim, h1_cms, h1_tm⟩ :=
      start_keeping_wf bR bM eR eM c hcms htimes
    rw [hc1, bind_ok] at hset
    let p : U64 × U64 :=
      if c1.user_timeout_ms = seq.FAR then (c1.now, c1.now) else (c1.last_heard, c1.outstanding_since)
    have hp : (if c1.user_timeout_ms = seq.FAR then ok (c1.now, c1.now) else ok (c1.last_heard, c1.outstanding_since)) = ok p := by
      dsimp only [p]; split <;> rfl
    have hp_le : HasFourTuple c1.state → p.1.val ≤ c1.now.val ∧ p.2.val ≤ c1.now.val := by
      intro hft; dsimp only [p]; split
      · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨(h1_tm hft).2.2, (h1_tm hft).2.1⟩
    rw [hp, bind_ok, uncurry_apply_pair] at hset
    obtain ⟨i2, hi2, hi2_far, hi2_fin⟩ := clamp_idle_ms_spec ms
    rw [hi2, bind_ok] at hset
    have hi2_wf : i2 = seq.FAR ∨ (1 ≤ i2.val ∧ i2.val ≤ seq.FAR.val / 4) := by
      by_cases hf : ms = seq.FAR
      · exact Or.inl (hi2_far hf)
      · right
        have hv := hi2_fin hf
        have hmax : U64.max = 18446744073709551615 := U64.max_eq
        rw [hv, hfar_val]
        split <;> omega
    have hfinish : ∀ (ow1 : Bool),
        Aeneas.Std.bind (alive.Conn.settle_idle bR bM eR eM
          { c1 with owes := ow1, user_timeout_ms := i2, last_heard := p.1, outstanding_since := p.2 })
          (fun self2 => alive.Conn.arm_idle bR bM eR eM self2) = ok c' →
        SettingWf c c' (.UserTimeoutMs ms) := by
      intro ow1 hrest
      let c2 : conn.Conn B E :=
        { c1 with owes := ow1, user_timeout_ms := i2, last_heard := p.1, outstanding_since := p.2 }
      obtain ⟨idl, hsidl, hidl_iff⟩ := settle_idle_wf bR bM eR eM c2
      rw [hsidl, bind_ok] at hrest
      have hc2_tm : HasFourTuple c1.state →
          c1.keep_alive_from.val ≤ c1.now.val ∧ p.2.val ≤ c1.now.val ∧ p.1.val ≤ c1.now.val :=
        fun hft => ⟨(h1_tm hft).1, (hp_le hft).2, (hp_le hft).1⟩
      obtain ⟨ka, ut, idle1, w, harm, -, hw, hcl, hpos⟩ := arm_idle_full_spec bR bM eR eM
        { c2 with idle := idl } (by simpa [c2, h1_ka] using hka_ms) hi2_wf hidl_iff hc2_tm
      rw [harm] at hrest
      obtain rfl := ok_inj hrest
      refine ⟨hpres, by simpa [c2] using congrArg conn.Reports.urgent_remaining h1_rep, h1_cms,
        by simpa [c2, h1_ad] using hack_le, by simpa [c2, h1_ch] using hchal_le,
        by simpa [c2, h1_ka] using hka_ms, hi2_wf, hidl_iff, ?_, hc2_tm, hpos,
        by simpa [c2] using h1_nag, by simpa [c2] using congrArg conn.Reports.enabled h1_rep,
        by simpa [c2] using h1_tos, by simpa [c2] using h1_hl⟩
      intro hlis
      have hlis_c : c.state = .Listen := h1_st ▸ hlis
      obtain ⟨h1, h2, h3, h4⟩ := hlis_of_wake hlis_c
      have hi_far : idle1 = seq.FAR := (hcl (Or.inr hlis)).2.2
      apply UScalar.eq_of_val_eq
      dsimp only
      rw [hw, h1_tim, h1, h2, h3, h4, hi_far]
      simp
    cases hst1 : c1.state <;> (
      simp only [hst1, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hset
      rw [← hst1] at hset
      exact hfinish _ hset)
  | KeepAliveMs ms =>
    unfold conn.Conn.apply_setting at hset
    dsimp only at hset
    unfold alive.Conn.set_keep_alive at hset
    obtain ⟨c1, hc1, h1_st, h1_now, _, h1_ut, h1_ad, h1_ch, h1_nag, h1_rep, h1_tos, h1_hl, h1_tim, h1_cms, h1_tm⟩ :=
      start_keeping_wf bR bM eR eM c hcms htimes
    rw [hc1, bind_ok] at hset
    let p : U8 × U64 :=
      if c1.keep_alive_ms = seq.FAR then (0#u8, c1.now) else (c1.probes_unanswered, c1.keep_alive_from)
    have hkf : (if c1.keep_alive_ms = seq.FAR then ok (0#u8, c1.now) else ok (c1.probes_unanswered, c1.keep_alive_from)) = ok p := by
      dsimp only [p]; split <;> rfl
    have hkf_le : HasFourTuple c1.state → p.2.val ≤ c1.now.val := by
      intro hft; dsimp only [p]; split
      · exact Nat.le_refl _
      · exact (h1_tm hft).1
    rw [hkf, bind_ok, uncurry_apply_pair] at hset
    obtain ⟨i1, hi1, hi1_far, hi1_fin⟩ := clamp_idle_ms_spec ms
    rw [hi1, bind_ok] at hset
    have hi1_wf : i1 = seq.FAR ∨ (1 ≤ i1.val ∧ i1.val ≤ seq.FAR.val / 4) := by
      by_cases hf : ms = seq.FAR
      · exact Or.inl (hi1_far hf)
      · right
        have hv := hi1_fin hf
        have hmax : U64.max = 18446744073709551615 := U64.max_eq
        rw [hv, hfar_val]
        split <;> omega
    have hfinish : ∀ (ow1 : Bool),
        Aeneas.Std.bind (alive.Conn.settle_idle bR bM eR eM
          { c1 with owes := ow1, keep_alive_owed := .No, probes_unanswered := p.1, keep_alive_ms := i1, keep_alive_from := p.2 })
          (fun self2 => alive.Conn.arm_idle bR bM eR eM self2) = ok c' →
        SettingWf c c' (.KeepAliveMs ms) := by
      intro ow1 hrest
      let c2 : conn.Conn B E :=
        { c1 with owes := ow1, keep_alive_owed := .No, probes_unanswered := p.1, keep_alive_ms := i1, keep_alive_from := p.2 }
      obtain ⟨idl, hsidl, hidl_iff⟩ := settle_idle_wf bR bM eR eM c2
      rw [hsidl, bind_ok] at hrest
      have hc2_tm : HasFourTuple c1.state →
          p.2.val ≤ c1.now.val ∧ c1.outstanding_since.val ≤ c1.now.val ∧ c1.last_heard.val ≤ c1.now.val :=
        fun hft => ⟨hkf_le hft, (h1_tm hft).2.1, (h1_tm hft).2.2⟩
      obtain ⟨ka, ut, idle1, w, harm, -, hw, hcl, hpos⟩ := arm_idle_full_spec bR bM eR eM
        { c2 with idle := idl } hi1_wf (by simpa [c2, h1_ut] using hut_ms) hidl_iff hc2_tm
      rw [harm] at hrest
      obtain rfl := ok_inj hrest
      refine ⟨hpres, by simpa [c2] using congrArg conn.Reports.urgent_remaining h1_rep, h1_cms,
        by simpa [c2, h1_ad] using hack_le, by simpa [c2, h1_ch] using hchal_le,
        hi1_wf, by simpa [c2, h1_ut] using hut_ms, hidl_iff, ?_, hc2_tm, hpos,
        by simpa [c2] using h1_nag, by simpa [c2] using congrArg conn.Reports.enabled h1_rep,
        by simpa [c2] using h1_tos, by simpa [c2] using h1_hl⟩
      intro hlis
      have hlis_c : c.state = .Listen := h1_st ▸ hlis
      obtain ⟨h1, h2, h3, h4⟩ := hlis_of_wake hlis_c
      have hi_far : idle1 = seq.FAR := (hcl (Or.inr hlis)).2.2
      apply UScalar.eq_of_val_eq
      dsimp only
      rw [hw, h1_tim, h1, h2, h3, h4, hi_far]
      simp
    cases hst1 : c1.state <;> (
      simp only [hst1, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hset
      rw [← hst1] at hset
      exact hfinish _ hset)
  | Reports on =>
    unfold conn.Conn.apply_setting conn.Conn.set_reports at hset
    cases on <;> (
      simp only [↓reduceIte, Bool.false_eq_true] at hset
      obtain rfl := ok_inj hset
      exact ⟨hpres, rfl, hcms, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes, hidle_pos, rfl, rfl, rfl, rfl⟩)
  | Tos v =>
    unfold conn.Conn.apply_setting at hset
    dsimp only at hset
    unfold conn.Conn.set_tos at hset
    obtain ⟨m, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM { c with tos := v }
    have hsound := refresh_cold_mask_sound bR bM eR eM { c with tos := v } m hm
    rw [hm] at hset
    obtain rfl := ok_inj hset
    exact ⟨hpres, rfl, hsound, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes, hidle_pos, rfl, rfl, rfl, rfl⟩
  | HopLimit hl =>
    cases hl with
    | Default =>
      unfold conn.Conn.apply_setting at hset
      dsimp only at hset
      unfold conn.Conn.set_hop_limit at hset
      obtain ⟨m, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM { c with hop_limit := none }
      have hsound := refresh_cold_mask_sound bR bM eR eM { c with hop_limit := none } m hm
      simp only [hm, bind_ok] at hset
      obtain rfl := ok_inj hset
      exact ⟨hpres, rfl, hsound, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes, hidle_pos, rfl, rfl, rfl, rfl⟩
    | Set v =>
      unfold conn.Conn.apply_setting at hset
      dsimp only at hset
      unfold conn.Conn.set_hop_limit at hset
      by_cases hv : v = 0#u8
      · simp only [hv, ↓reduceIte, bind_ok] at hset
        obtain rfl := ok_inj hset
        exact ⟨hpres, rfl, hcms, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes, hidle_pos,
          rfl, rfl, rfl, by simp [hv]⟩
      · simp only [hv, ↓reduceIte] at hset
        obtain ⟨m, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM { c with hop_limit := some v }
        have hsound := refresh_cold_mask_sound bR bM eR eM { c with hop_limit := some v } m hm
        simp only [hm, bind_ok] at hset
        obtain rfl := ok_inj hset
        exact ⟨hpres, rfl, hsound, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes, hidle_pos,
          rfl, rfl, rfl, by simp [hv]⟩
  | Timestamps on =>
    unfold conn.Conn.apply_setting at hset
    dsimp only at hset
    unfold conn.Conn.set_timestamps at hset
    obtain rfl := ok_inj hset
    exact ⟨hpres, rfl, hcms, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes, hidle_pos, rfl, rfl, rfl, rfl⟩
  | Ecn on =>
    unfold conn.Conn.apply_setting at hset
    dsimp only at hset
    unfold conn.Conn.set_ecn at hset
    cases on <;> (
      simp only [↓reduceIte, Bool.false_eq_true, bind_ok] at hset
      obtain ⟨m, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM _
      have hsound := refresh_cold_mask_sound bR bM eR eM _ m hm
      rw [hm] at hset
      obtain rfl := ok_inj hset
      exact ⟨hpres, rfl, hsound, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes, hidle_pos, rfl, rfl, rfl, rfl⟩)
  | AckDelayMs ms =>
    unfold conn.Conn.apply_setting at hset
    dsimp only at hset
    by_cases hgt : ms > 200#u64
    · simp only [hgt, ↓reduceIte] at hset
      obtain rfl := ok_inj hset
      have h200 : (200#u64 : U64).val ≤ 200 := by decide
      exact ⟨hpres, rfl, hcms, h200, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes, hidle_pos, rfl, rfl, rfl, rfl⟩
    · simp only [hgt, ↓reduceIte] at hset
      obtain rfl := ok_inj hset
      exact ⟨hpres, rfl, hcms, by scalar_tac, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes, hidle_pos, rfl, rfl, rfl, rfl⟩
  | Cubic on =>
    unfold conn.Conn.apply_setting at hset
    dsimp only at hset
    unfold conn.Conn.set_congestion_control at hset
    cases on <;> (
      simp only [↓reduceIte, Bool.false_eq_true, bind_ok] at hset
      obtain ⟨m, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM _
      have hsound := refresh_cold_mask_sound bR bM eR eM _ m hm
      rw [hm] at hset
      obtain rfl := ok_inj hset
      exact ⟨hpres, rfl, hsound, hack_le, hchal_le, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes, hidle_pos, rfl, rfl, rfl, rfl⟩)
  | ChallengeAckLimit limit =>
    unfold conn.Conn.apply_setting at hset
    dsimp only at hset
    unfold conn.Conn.set_challenge_ack_limit at hset
    by_cases hgt : c.challenge.count > limit
    · simp only [hgt, ↓reduceIte] at hset
      obtain rfl := ok_inj hset
      exact ⟨hpres, rfl, hcms, hack_le, Nat.le_refl _, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes, hidle_pos, rfl, rfl, rfl, rfl⟩
    · simp only [hgt, ↓reduceIte] at hset
      obtain rfl := ok_inj hset
      exact ⟨hpres, rfl, hcms, hack_le, by scalar_tac, hka_ms, hut_ms, hidle_iff, hlis_wake, htimes, hidle_pos, rfl, rfl, rfl, rfl⟩

/-! ## Shared `TcpTopRel` stepper for updating one live slot with `SettingPreserves` -/

/-- Step `TcpTopRel` when slot `i` (currently live, non-`Closed`, record `nm`) is
updated to `row'` preserving all structural fields (`SettingPreserves`) and
appending `.host (.conn nm ⟨none, none, .entry (.user t uc)⟩)` (`Status` or one
of the 7 RFC-visible `Set` calls). -/
theorem step_status_or_setting_conn {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (i : Usize) (row row' : conn.Conn Bf Rn) (uc : UserCall)
    (hRel : TcpTopRel mem laws config key s l h)
    (hrec : ∀ {s0 l0 h0}, TcpTopRel mem laws config key s0 l0 h0 →
      (tcpHostForm config.receive_bytes key).Recoverable l0
        ((tcpHostForm config.receive_bytes key).latest l0))
    (heff : eff.val = max s.clock.val now.val)
    (hslot : SlotSome mem s i row)
    (hne_cl : row.state ≠ .Closed)
    (hfields :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      s'.reports_owed = s.reports_owed ∧ s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at ∧ s'.clock = eff)
    (hcnt_eq : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hrow_eq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      if j = i then ok (some row') else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hpres : SettingPreserves { row with now := row'.now } row')
    (hurg_rem : row'.reports.urgent_remaining = row.reports.urgent_remaining)
    (hcms : ColdMaskSound row')
    (hnow_ge : row.now.val ≤ row'.now.val) (hnow_le : row'.now.val ≤ eff.val)
    (hack_le : row'.ack_delay_ms.val ≤ 200)
    (hchal_le : row'.challenge.count.val ≤ row'.challenge.limit.val)
    (hka_ms : row'.keep_alive_ms = seq.FAR ∨ (1 ≤ row'.keep_alive_ms.val ∧ row'.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hut_ms : row'.user_timeout_ms = seq.FAR ∨ (1 ≤ row'.user_timeout_ms.val ∧ row'.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hidle_iff : row'.idle = conn.Idle.Off ↔ (row'.keep_alive_ms = seq.FAR ∧ row'.user_timeout_ms = seq.FAR))
    (hlis_wake : row'.state = .Listen → row'.timers.wake = seq.FAR)
    (htimes : HasFourTuple row'.state →
      row'.keep_alive_from.val ≤ row'.now.val ∧ row'.outstanding_since.val ≤ row'.now.val ∧ row'.last_heard.val ≤ row'.now.val)
    (hidle_pos : row'.timers.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive row' ∧ ∃ t_arm, t_arm ≤ row'.now.val ∧ t_arm < row'.timers.idle.val)
    (huc : IsStatusOrSetting uc)
    (hsettings_new : ∀ (tr : List (Entry Msg)),
      nagleOn tcpEndpointConfig tr = (match row.nagle with | .On => true | .Off => false) →
      reportsOn tcpEndpointConfig tr = (match row.reports.enabled with | .On => true | .Off => false) →
      diffservNow tcpEndpointConfig tr = row.tos.val / 4 →
      ttlNow tcpEndpointConfig tr = (match row.hop_limit with | none => tcpEndpointConfig.ttl | some v => v.val) →
      let t := (tcpHostForm config.receive_bytes key).clock l now
      nagleOn tcpEndpointConfig (tr ++ [.user t uc]) = (match row'.nagle with | .On => true | .Off => false) ∧
      reportsOn tcpEndpointConfig (tr ++ [.user t uc]) = (match row'.reports.enabled with | .On => true | .Off => false) ∧
      diffservNow tcpEndpointConfig (tr ++ [.user t uc]) = row'.tos.val / 4 ∧
      ttlNow tcpEndpointConfig (tr ++ [.user t uc]) = (match row'.hop_limit with | none => tcpEndpointConfig.ttl | some v => v.val))
    (hbelow : tookBelow tcpReading h xs = [])
    (habove : tookAbove tcpReading h xs = [.call (slotRecordId i row) uc.toAsk])
    (hup : List.Forall₂ tcpReading.up (ups xs) (HostEv.conn (Message := Msg) (slotRecordId i row)
      ⟨none, none, .entry (.user ((tcpHostForm config.receive_bytes key).clock l now) uc)⟩).up)
    (hdown : downs xs = []) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev : CallsEv Msg := .host (.conn (slotRecordId i row) ⟨none, none, .entry (.user t uc)⟩)
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) ∧
    r.At t [ev] ∧ OnTime r l [ev] t t := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let nm := slotRecordId i row
  let tg : Tagged Msg := ⟨none, none, .entry (.user t uc)⟩
  let he : HostEv Msg := .conn nm tg
  let ev : CallsEv Msg := .host he
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by
    rw [heff, hRel.clock_inv.clock_eq]; exact Nat.max_comm _ _
  have hle_lat : r.latest l ≤ t := Nat.le_max_right now.val (r.latest l)
  have hlat_eq : r.latest (l ++ [ev]) = t := latest_append_eq_clock l ev now rfl
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by
    rw [toHostLog_append]; rfl
  have hnd' : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing rfl hle_lat
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    cases owedFrom OwedState.empty l <;> simp [owedFrom, HostCalls.owedStep, noDeferredReply, ev, he]
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] l <;> simp [pendingReportsFrom, HostCalls.reportsStep, ev]
  -- Extract witness `(cs, hreads, hrows, hnb, hdue)` and live incarnation `inc` for slot `i`
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hwf_i := hrows.slot_wf i row hslot
  have hinc_ex : ∃ inc, (cs nm).getLast? = some inc ∧
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc ∧ row.generation.val > 0 := by
    cases hst : row.state with
    | Closed => exact absurd hst hne_cl
    | Listen => exact (hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst).2
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by simp [HasFourTuple, hst]) with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, inc, hlast, hm, hgp⟩
      exact ⟨inc, hlast, hm, hgp⟩
  obtain ⟨inc, hinc_last, hrm, hgen_pos⟩ := hinc_ex
  have hcs_split : ∃ init, cs nm = init ++ [inc] := by
    cases hcs : cs nm with
    | nil => rw [hcs] at hinc_last; cases hinc_last
    | cons a rest =>
      rw [hcs] at hinc_last
      have hne : a :: rest ≠ [] := by simp
      have hlast : (a :: rest).getLast hne = inc := by
        rw [List.getLast?_eq_getLast_of_ne_nil hne] at hinc_last
        exact Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, by rw [← hlast, List.dropLast_append_getLast hne]⟩
  obtain ⟨init, hcs_nm⟩ := hcs_split
  let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.user t uc)] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  -- Verify `inc'` properties
  have hinc'_entries : entries inc'.log = entries inc.log ++ [.user t uc] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = entries (inc.carried ++ inc.own) ++ [.user t uc]
    rw [← List.append_assoc, entries_snoc_entry]
  have hinc'_proto : inc'.proto = inc.proto := by
    show proj (entries inc'.log) = proj (entries inc.log)
    rw [hinc'_entries, proj_snoc_user]
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hreads.1 nm hrm.in_names
  have hinc_ok : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  obtain ⟨net, hnet, hev_ok, htrace⟩ := hinc_ok
  have htime_host : ∀ a ∈ toHostLog l, ∀ ta tb, a.time = some ta → tg.ev.time = some tb → ta ≤ tb := by
    intro a ha ta tb hta htb
    simp only [tg, Ev.time, Entry.time, Option.some.injEq] at htb
    subst htb
    exact Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta) (by rw [ht_eq_eff]; exact hclk_le)
  have hent_le : ∀ e ∈ entries inc.log, e.time ≤ t :=
    mem_inc_entries_time_le hreads hrm.in_names hinc_mem (fun e he ta hta =>
      Nat.le_trans (hRel.clock_inv.host_time_le e he ta hta) (by rw [ht_eq_eff]; exact hclk_le))
  have hlive_uc : uc = .status → connectionLive inc.agreed (entries inc.log) (inc.start == .reopened) = true := by
    intro _
    cases hst : row.state with
    | Closed => exact absurd hst hne_cl
    | Listen =>
      exact connectionLive_of_listening inc.agreed (entries inc.log) (inc.start == .reopened)
        (hrm.listen_sync hst).2.1
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      exact (hrm.live_sync (by simp [HasFourTuple, hst])).1
  obtain ⟨htrace', hno'⟩ := endpointTraceUntimed_and_noPending_snoc_status_or_setting
    (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
    inc.agreed (entries inc.log) (inc.start == .reopened) t uc
    htrace hrm.no_pending_obl hent_le huc hlive_uc
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net, hnet, ?_, ?_⟩
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hev_ok x hx
      · trivial
    · show EndpointTraceUntimed _ _ _ _ _ inc.agreed (entries inc'.log) (inc.start == .reopened)
      rw [hinc'_entries]; exact htrace'
  have hreop' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc']) := by
    have h0 := hrec_nm.2.2.2.1
    rw [hcs_nm] at h0
    exact incReopens_snoc_last_user init inc t uc h0
  have hnot_open : ∀ t0 la, tg.ev ≠ .entry (.user t0 (.openPassive la)) := by
    intro t0 la h; cases uc <;> simp [IsStatusOrSetting] at huc <;> cases h
  have hnot_act : ∀ t0 la b0 r0, tg.ev ≠ .entry (.user t0 (.openActive la b0 r0)) := by
    intro t0 la b0 r0 h; cases uc <;> simp [IsStatusOrSetting] at huc <;> cases h
  have htot : (subLog nm (toHostLog l)).length = totalOwn (init ++ [inc]) := by
    have hfl := congrArg List.length hrec_nm.2.2.2.2.2.1
    rw [hcs_nm] at hfl
    simpa [totalOwn] using hfl
  have hstate_same : stateOf (init ++ [inc']) ((subLog nm (toHostLog l)).length + 1)
      (awaitsAt nm (toHostLog l ++ [he])) = recordAt cs (toHostLog l) nm := by
    have haw : awaitsAt nm (toHostLog l ++ [he]) = awaitsAt nm (toHostLog l) :=
      awaitsAt_snoc_non_open nm (toHostLog l) tg (by cases uc <;> simp [IsStatusOrSetting] at huc <;> rfl)
    rw [haw]
    unfold recordAt stateOf
    rw [hcs_nm]
    have hge_init : totalOwn init ≤ (subLog nm (toHostLog l)).length := by
      rw [htot, totalOwn_append]; omega
    rw [current_append_right init [inc'] (by simp) (by omega),
        current_append_right init [inc] (by simp) hge_init]
    have hsub_eq : (subLog nm (toHostLog l)).length - totalOwn init = inc.own.length := by
      rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
    have hsub1 : (subLog nm (toHostLog l)).length + 1 - totalOwn init = inc.own.length + 1 := by omega
    simp only [current, hsub_eq, hsub1, inc', List.take_length]
    have htake1 : (inc.own ++ [Ev.entry (.user t uc)]).take (inc.own.length + 1) = inc.own ++ [Ev.entry (.user t uc)] := by
      rw [List.take_of_length_le (by simp)]
    rw [htake1]
    have hp1 : proj (entries (inc.carried ++ (inc.own ++ [Ev.entry (.user t uc)]))) = proj (entries (inc.carried ++ inc.own)) := by
      rw [← List.append_assoc, proj_entries_snoc_user]
    have hl1 : listens (inc.carried ++ (inc.own ++ [Ev.entry (.user t uc)])) = listens (inc.carried ++ inc.own) := by
      rw [← List.append_assoc, listens_snoc_status_or_setting _ t uc huc]
    simp [hp1, hl1]
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
    rw [hthl]
    exact hostReads_snoc_existing_conn hreads nm tg init inc hrm.in_names hcs_nm
      (fun hend => by rw [hinc'_proto] at hend; exact False.elim (by rw [hrm.not_ended] at hend; cases hend))
      hreop' (by cases uc <;> simp [IsStatusOrSetting] at huc <;>
        simp [TagOk, Fits, OpensOk, Ev.addressed, Ev.ends, Ev.openCall, tg]) hinc'_ok
      (by simp [EvOk, tg]) hnot_open htime_host
      (fun nm' p hne hp => by
        rw [hstate_same] at hp
        have hu := hreads.2.2.2.1 (toHostLog l).length nm nm' p (Ne.symm hne)
        simpa using hu (by simpa using hp))
      (fun t0 la b0 r0 _ hy => False.elim (hnot_act t0 la b0 r0 hy))
  -- Establish `Kept`
  have hAllow' : r.Allowed (l ++ [ev]) := by
    obtain ⟨_, hq_some, hpr_some, _⟩ := hRel.kept.allowed
    exact ⟨⟨cs', hreads'⟩, by rw [howed_eq]; exact hq_some, by rw [hrep_eq]; exact hpr_some, hnd'⟩
  have hKept' : Kept r tcpReading (l ++ [ev]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨hAllow', ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append, hbelow]
      simp [ev, he, tg, CallsEv.below, HostEv.below, Tagged.below, TcpProtoSpec.Ev.below]
    · show (l ++ [ev]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append, habove]
      simp [ev, he, tg, nm, CallsEv.above, HostEv.above, Tagged.above, TcpProtoSpec.Ev.above]
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hRel.kept.up (by simpa [ev, CallsEv.up] using hup)
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append, hdown]
      exact forall₂_append hRel.kept.down (by simp [ev, he, tg, CallsEv.down, HostEv.down, Tagged.down, TcpProtoSpec.Ev.down])
  -- Slot correspondence between `s` and `s'`
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (i = j ∧ row' = rj) ∨ (j ≠ i ∧ SlotSome mem s j rj) := by
    intro j rj
    constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt_eq] at hn; rw [hrow_eq j] at hr
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hji, ↓reduceIte] at hr; exact Or.inr ⟨hji, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · obtain ⟨n, hn, hi, _⟩ := hslot
        exact ⟨n, hcnt_eq.trans hn, hi, by rw [hrow_eq i]; simp⟩
      · exact ⟨n, hcnt_eq.trans hn, hj, by rw [hrow_eq j]; simp [hne, hr]⟩
  have hslot_id_eq : slotRecordId i row' = nm := by simp [slotRecordId, nm, hpres.generation]
  have hnames_eq : names (toHostLog (l ++ [ev])) = names (toHostLog l) ++ [nm] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; rfl
  have hnames_iff : ∀ n, n ∈ names (toHostLog (l ++ [ev])) ↔ n ∈ names (toHostLog l) := by
    intro n; rw [hnames_eq, List.mem_append, List.mem_singleton]
    exact ⟨fun h => h.elim id (fun heq => heq ▸ hrm.in_names), Or.inl⟩
  have haw_eq : ∀ n, awaitsAt n (toHostLog (l ++ [ev])) = awaitsAt n (toHostLog l) := by
    intro n; rw [hthl]
    by_cases hnn : n = nm
    · subst hnn; exact awaitsAt_snoc_non_open nm (toHostLog l) tg (by cases uc <;> simp [IsStatusOrSetting] at huc <;> rfl)
    · exact awaitsAt_snoc_ne (Ne.symm hnn) (toHostLog l) tg
  -- `RowMatchesInc` for the updated row `(row', inc')`
  have hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc' := by
    have hst_eq : row'.state = row.state := hpres.state
    have hset_sync := hsettings_new (entries inc.log)
      hrm.settings_sync.1 hrm.settings_sync.2.1 hrm.settings_sync.2.2.1 hrm.settings_sync.2.2.2.1
    refine
      { in_names := (hnames_iff nm).mpr hrm.in_names
        not_ended := by rw [hinc'_proto]; exact hrm.not_ended
        not_awaiting_rst := by rw [hinc'_proto]; exact hrm.not_awaiting_rst
        not_pending_abort := by rw [hinc'_proto]; exact hrm.not_pending_abort
        no_abort_call := by
          rw [hinc'_entries, List.any_append]
          have hu_na : (Entry.user t uc : Entry Msg).abortCall = false := by
            cases uc <;> simp [IsStatusOrSetting] at huc <;> rfl
          simp [hrm.no_abort_call, hu_na]
        no_owed_rst := by rw [hinc'_proto]; exact hrm.no_owed_rst
        no_pending_obl := by rw [hinc'_entries]; exact hno'
        pair_eq := fun hft => by rw [hpres.ends]; exact hrm.pair_eq (hst_eq ▸ hft)
        phase_eq := by rw [hinc'_proto, hrm.phase_eq]; simp [rowPhase, hst_eq, hpres.send]
        listening_eq := by rw [hinc'_entries, listening_snoc_status_or_setting _ t uc huc, hrm.listening_eq, hst_eq]
        listen_sync := fun hlis => by
          obtain ⟨h1, h2, h3⟩ := hrm.listen_sync (hst_eq ▸ hlis)
          refine ⟨?_, ?_, ?_⟩
          · show listens (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = true
            rw [← List.append_assoc, listens_snoc_status_or_setting _ t uc huc]; exact h1
          · rw [hinc'_entries, listening_snoc_status_or_setting _ t uc huc]; exact h2
          · rw [haw_eq, hpres.bound, hpres.ends]; exact h3
        live_sync := fun hft => by
          obtain ⟨h1, h2⟩ := hrm.live_sync (hst_eq ▸ hft)
          refine ⟨?_, ?_⟩
          · rw [hinc'_entries, connectionLive_snoc_status_or_setting _ _ _ t uc huc]; exact h1
          · show listens (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = false
            rw [← List.append_assoc, listens_snoc_status_or_setting _ t uc huc]; exact h2
        state_sync := fun hft => by
          rw [hinc'_proto, hst_eq]; exact hrm.state_sync (hst_eq ▸ hft)
        fin_called_iff := fun hft => by
          rw [hinc'_entries, any_closeCall_snoc_status_or_setting _ t uc huc, hpres.send]
          exact hrm.fin_called_iff (hst_eq ▸ hft)
        fin_in_closing := fun hcl => by
          rw [hpres.send]; exact hrm.fin_in_closing (hst_eq ▸ hcl)
        fin_sent_iff := fun hft => by
          rw [hinc'_proto, hpres.send]; exact hrm.fin_sent_iff (hst_eq ▸ hft)
        snd_sync := fun hft hlt => by
          rw [hinc'_proto, hpres.send]; exact hrm.snd_sync (hst_eq ▸ hft) (hpres.send ▸ hlt)
        unsent_syn_no_syns := fun hft heq => by
          rw [hinc'_proto]; exact hrm.unsent_syn_no_syns (hst_eq ▸ hft) (hpres.send ▸ heq)
        rcv_sync := fun hft hns => by
          rw [hinc'_proto, hpres.recv]; exact hrm.rcv_sync (hst_eq ▸ hft) (hst_eq ▸ hns)
        agreed_sync := fun hft hns => by
          rw [hpres.agreed]; exact hrm.agreed_sync (hst_eq ▸ hft) (hst_eq ▸ hns)
        our_syns_ws := by rw [hinc'_proto]; exact hrm.our_syns_ws
        ts_sync := fun hft hst_on => by
          rw [hinc'_proto, hpres.ts_recent, hpres.last_ack_sent, hpres.recv]
          exact hrm.ts_sync (hst_eq ▸ hft) (hpres.agreed ▸ hst_on)
        settings_sync := by
          rw [hinc'_entries]
          exact ⟨hset_sync.1, hset_sync.2.1, hset_sync.2.2.1, hset_sync.2.2.2, by
            rw [openedPassively_snoc_status_or_setting _ t uc huc, hpres.opened]
            exact hrm.settings_sync.2.2.2.2⟩
        sent_before := fun hft => by
          rw [hinc'_proto, textStart, hpres.send]; exact hrm.sent_before (hst_eq ▸ hft)
        written_eq := fun hft => by
          rw [hinc'_entries, written_snoc_status_or_setting _ t uc huc, sentNew_snoc_status_or_setting,
              textStart, hpres.send]
          exact hrm.written_eq (hst_eq ▸ hft)
        send_buf_bytes := fun hft => by
          rw [hinc'_entries, sendStream_snoc_status_or_setting _ t uc huc, textStart, hpres.send]
          exact hrm.send_buf_bytes (hst_eq ▸ hft)
        recv_buf_bytes := fun hft hns => by
          rw [hinc'_entries, receivedStream_snoc_status_or_setting _ t uc huc, hinc'_proto,
              hpres.recv, hpres.recv_cold]
          exact hrm.recv_buf_bytes (hst_eq ▸ hft) (hst_eq ▸ hns)
        recv_early_bytes := fun hft hns => by
          rw [hinc'_proto, hpres.recv]
          exact hrm.recv_early_bytes (hst_eq ▸ hft) (hst_eq ▸ hns) }
  -- `RowMatchesInc` transport for unchanged rows
  have hrm_other : ∀ n r0 c0, RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 := fun n r0 c0 hm =>
    { in_names := (hnames_iff n).mpr hm.in_names
      not_ended := hm.not_ended, not_awaiting_rst := hm.not_awaiting_rst,
      not_pending_abort := hm.not_pending_abort, no_abort_call := hm.no_abort_call,
      no_owed_rst := hm.no_owed_rst,
      no_pending_obl := hm.no_pending_obl,
      pair_eq := hm.pair_eq, phase_eq := hm.phase_eq, listening_eq := hm.listening_eq,
      listen_sync := fun hl => by
        obtain ⟨h1, h2, h3⟩ := hm.listen_sync hl
        exact ⟨h1, h2, by rw [haw_eq]; exact h3⟩,
      live_sync := hm.live_sync, state_sync := hm.state_sync,
      fin_called_iff := hm.fin_called_iff, fin_in_closing := hm.fin_in_closing,
      fin_sent_iff := hm.fin_sent_iff, snd_sync := hm.snd_sync,
      unsent_syn_no_syns := hm.unsent_syn_no_syns, rcv_sync := hm.rcv_sync,
      agreed_sync := hm.agreed_sync, our_syns_ws := hm.our_syns_ws, ts_sync := hm.ts_sync,
      settings_sync := hm.settings_sync,
      sent_before := hm.sent_before, written_eq := hm.written_eq,
      send_buf_bytes := hm.send_buf_bytes, recv_buf_bytes := hm.recv_buf_bytes,
      recv_early_bytes := hm.recv_early_bytes }
  have hrm_other_back : ∀ n r0 c0, RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hm =>
    { in_names := (hnames_iff n).mp hm.in_names
      not_ended := hm.not_ended, not_awaiting_rst := hm.not_awaiting_rst,
      not_pending_abort := hm.not_pending_abort, no_abort_call := hm.no_abort_call,
      no_owed_rst := hm.no_owed_rst,
      no_pending_obl := hm.no_pending_obl,
      pair_eq := hm.pair_eq, phase_eq := hm.phase_eq, listening_eq := hm.listening_eq,
      listen_sync := fun hl => by
        obtain ⟨h1, h2, h3⟩ := hm.listen_sync hl
        exact ⟨h1, h2, by rw [haw_eq] at h3; exact h3⟩,
      live_sync := hm.live_sync, state_sync := hm.state_sync,
      fin_called_iff := hm.fin_called_iff, fin_in_closing := hm.fin_in_closing,
      fin_sent_iff := hm.fin_sent_iff, snd_sync := hm.snd_sync,
      unsent_syn_no_syns := hm.unsent_syn_no_syns, rcv_sync := hm.rcv_sync,
      agreed_sync := hm.agreed_sync, our_syns_ws := hm.our_syns_ws, ts_sync := hm.ts_sync,
      settings_sync := hm.settings_sync,
      sent_before := hm.sent_before, written_eq := hm.written_eq,
      send_buf_bytes := hm.send_buf_bytes, recv_buf_bytes := hm.recv_buf_bytes,
      recv_early_bytes := hm.recv_early_bytes }
  have hslot_ne_nm : ∀ j rj, j ≠ i → SlotSome mem s j rj → slotRecordId j rj ≠ nm := by
    intro j rj hji _ heq
    have hinj := tcpNameId_inj heq
    exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row hinj)
  have hrow'_pend : rowPendingReports row' = rowPendingReports row := by
    simp [rowPendingReports, hpres.reports_close, hpres.reports_urgent, hurg_rem, hpres.reports_icmp, hpres.reports_r1]
  have hrec_pre := hrec hRel
  have hRel' : TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) := by
    refine
      { kept := hKept'
        clock_inv :=
          { key_eq := hfields.2.2.2.1.trans hRel.clock_inv.key_eq
            non_decreasing := hnd'
            clock_eq := by rw [hfields.2.2.2.2.2.2.2.2.2.2, hlat_eq, ht_eq_eff]
            host_time_le := fun e he' ta hta => by
              rw [hthl, List.mem_append, List.mem_singleton] at he'
              rw [hfields.2.2.2.2.2.2.2.2.2.2]
              rcases he' with hm | rfl
              · exact Nat.le_trans (hRel.clock_inv.host_time_le e hm ta hta) hclk_le
              · simp only [he, tg, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
                rw [← hta, ht_eq_eff]
            owed_cap_pos := by rw [hfields.1]; exact hRel.clock_inv.owed_cap_pos
            owed_cap_ok := by rw [hfields.1]; exact hRel.clock_inv.owed_cap_ok
            owed_len_le := by rw [hfields.1, hfields.2.2.1]; exact hRel.clock_inv.owed_len_le
            owed_start_lt := by rw [hfields.1, hfields.2.1]; exact hRel.clock_inv.owed_start_lt
            turn_bound := fun n hn hpos => by
              rw [hfields.2.2.2.2.1]; exact hRel.clock_inv.turn_bound n (hcnt_eq.symm.trans hn) hpos
            deferred_clock := fun hne => by
              rw [hfields.2.2.2.2.2.2.2.2.2.1, hfields.2.2.2.2.2.2.2.2.2.2]
              exact Nat.le_trans (hRel.clock_inv.deferred_clock (by rwa [← hfields.2.2.2.2.2.2.2.2.1])) hclk_le
            row_now_le := fun j rj hjs => by
              rw [hfields.2.2.2.2.2.2.2.2.2.2]
              rcases (hslot_cases j rj).mp hjs with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact hnow_le
              · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hsj) hclk_le }
        host_queue :=
          { owed_match := by
              rw [howed_eq]
              obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hRel.host_queue.owed_match
              refine ⟨ost, h1, by rw [hfields.2.2.1]; exact h2,
                fun k hk => by rw [hfields.1, hfields.2.1]; exact h3 k (by rwa [← hfields.2.2.1]), h4, ?_, ?_⟩
              · intro n entry hmem
                obtain ⟨j, rj, ends, sq, tos, hop, hsj, hid, hrst, hm⟩ := h5 n entry hmem
                by_cases hji : j = i
                · subst j
                  obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
                  rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
                  exact ⟨i, row', ends, sq, tos, hop, (hslot_cases i row').mpr (Or.inl ⟨rfl, rfl⟩),
                    by rwa [hslot_id_eq], by rw [hpres.reset]; exact hrst, hm⟩
                · exact ⟨j, rj, ends, sq, tos, hop, (hslot_cases j rj).mpr (Or.inr ⟨hji, hsj⟩), hid, hrst, hm⟩
              · intro j rj ends sq tos hop hsj hrst
                rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hslot_id_eq]; exact h6 i row ends sq tos hop hslot (by rwa [← hpres.reset])
                · exact h6 j rj ends sq tos hop hsj hrst
            deferred_rows_sync := fun ⟨j, rj, hsj, hst, hcd⟩ => by
              rw [hfields.2.2.2.2.2.2.2.2.1]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact hRel.host_queue.deferred_rows_sync ⟨i, row, hslot, by rwa [← hpres.state], by rwa [← hpres.cold_deferred]⟩
              · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hsj, hst, hcd⟩
            deferred_owed_imp := fun hne => by
              rw [hfields.2.2.1]; exact hRel.host_queue.deferred_owed_imp (by rwa [← hfields.2.2.2.2.2.2.2.2.1])
            deferred_mask_bits := by rw [hfields.2.2.2.2.2.2.2.2.1]; exact hRel.host_queue.deferred_mask_bits
            deferred_at_far := fun hz => by
              rw [hfields.2.2.2.2.2.2.2.2.2.1]; exact hRel.host_queue.deferred_at_far (by rwa [← hfields.2.2.2.2.2.2.2.2.1])
            reports_owed_sound := fun hf j rj hsj => by
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hpres.reports_pending]
                exact hRel.host_queue.reports_owed_sound (by rwa [← hfields.2.2.2.2.2.2.2.1]) i row hslot
              · exact hRel.host_queue.reports_owed_sound (by rwa [← hfields.2.2.2.2.2.2.2.1]) j rj hsj
            pending_reports_match := by
              rw [hrep_eq]
              obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hRel.host_queue.pending_reports_match
              refine ⟨prs, h1, hnd_p, ?_, ?_⟩
              · intro j rj hsj
                rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hpres.reports_pending, hrow'_pend]; exact h2 i row hslot
                · exact h2 j rj hsj
              · intro n rep
                rw [h3 n rep]
                constructor
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  by_cases hji : j = i
                  · subst j
                    obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
                    rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
                    exact ⟨i, row', (hslot_cases i row').mpr (Or.inl ⟨rfl, rfl⟩),
                      by rwa [hslot_id_eq], by rwa [hrow'_pend]⟩
                  · exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hji, hsj⟩), hid, hrp⟩
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                  · rw [hslot_id_eq] at hid; rw [hrow'_pend] at hrp
                    exact ⟨i, row, hslot, hid, hrp⟩
                  · exact ⟨j, rj, hsj, hid, hrp⟩ }
        witness := ?_ }
    -- Prove witness `(cs', hreads', hrows', hnb', hdue')`
    have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s' cs' (l ++ [ev]) j rj c0 →
        (i = j ∧ row' = rj ∧ inc' = c0) ∨
        (j ≠ i ∧ ActiveRowInc mem laws s cs l j rj c0) := by
      rintro j rj c0 ⟨hsj, hne, hlast, hrm0⟩
      rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hji, hsj⟩
      · rw [hslot_id_eq] at hlast
        simp only [cs', ↓reduceIte] at hlast
        rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton, Option.some.injEq] at hlast
        exact Or.inl ⟨rfl, rfl, hlast⟩
      · have hne_id := hslot_ne_nm j rj hji hsj
        simp only [cs', hne_id, ↓reduceIte] at hlast
        exact Or.inr ⟨hji, hsj, hne, hlast, hrm_other_back _ _ _ hrm0⟩
    refine ⟨cs', hreads', ?_, ?_, ?_⟩
    -- 1. RowsInv
    · refine
        { count_ok := by
            obtain ⟨n, h1, h2⟩ := hrows.count_ok
            exact ⟨n, hcnt_eq.trans h1, h2⟩
          gen_mono := fun j rj g hsj hmem => by
            rw [hnames_iff] at hmem
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.generation]; exact hrows.gen_mono i row g hslot hmem
            · exact hrows.gen_mono j rj g hsj hmem
          cold_mask_sound := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hcms
            · exact hrows.cold_mask_sound j rj hsj
          live_no_reset := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.reset]; exact hrows.live_no_reset i row hslot (by rw [← hpres.state]; exact hne)
            · exact hrows.live_no_reset j rj hsj hne
          reopen_no_syn_data := fun n hn c0 hc0 y m hcar => by
            rw [hnames_iff] at hn
            by_cases hnn : n = nm
            · subst hnn
              simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
              rcases hc0 with hci | rfl
              · exact hrows.reopen_no_syn_data nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hci) y m hcar
              · exact hrows.reopen_no_syn_data nm hn inc hinc_mem y m hcar
            · simp only [cs', hnn, ↓reduceIte] at hc0
              exact hrows.reopen_no_syn_data n hn c0 hc0 y m hcar
          all_syns_ws := fun n hn c0 hc0 hnc => by
            rw [hnames_iff] at hn
            by_cases hnn : n = nm
            · subst hnn
              simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
              rcases hc0 with hci | rfl
              · exact hrows.all_syns_ws nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hci) hnc
              · rw [hinc'_proto] at hnc ⊢
                exact hrows.all_syns_ws nm hn inc hinc_mem hnc
            · simp only [cs', hnn, ↓reduceIte] at hc0
              exact hrows.all_syns_ws n hn c0 hc0 hnc
          slot_wf := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hji, hsj⟩
            · -- Updated slot `i` holding `row'`
              have hst_eq : row'.state = row.state := hpres.state
              have hwf_s : RingWf (bufLaw laws) row'.recv.buffer ∧ RingWf (bufLaw laws) row'.send.buffer := by
                rw [hpres.recv, hpres.send]; exact ⟨hwf_i.1, hwf_i.2.1⟩
              refine ⟨hwf_s.1, hwf_s.2,
                by rw [hpres.recv]; exact hwf_i.2.2.1,
                by rw [hpres.send]; exact hwf_i.2.2.2.1,
                by rw [hpres.recv]; exact hwf_i.2.2.2.2.1,
                by rw [hpres.sacked]; exact hwf_i.2.2.2.2.2.1,
                by simp only [TcpLayerSackInv.SackBoardInv, hpres.sacked, hpres.send]; exact hwf_i.2.2.2.2.2.2.1,
                by rw [hpres.recv]; exact hwf_i.2.2.2.2.2.2.2.1,
                hack_le, hchal_le, hka_ms, hut_ms, hidle_iff,
                fun hcl => absurd (hst_eq ▸ hcl) hne_cl,
                fun hlis => ⟨hlis_wake hlis, inc',
                  by rw [hslot_id_eq]; simp [cs'], by rw [hslot_id_eq]; exact hrm',
                  by rw [hpres.generation]; exact hgen_pos⟩,
                fun hft => ?_⟩
              rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hst_eq ▸ hft) with
                ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                 a16, a17, a18, a19, _, _, _, a23, a24, a25, _⟩
              have htm := htimes hft
              exact ⟨by rw [hpres.send]; exact a1, by rw [hpres.send]; exact a2,
                by rw [hpres.send]; exact a3, by rw [hpres.send]; exact a4,
                by rw [hpres.send]; exact a5, by rw [hpres.send]; exact a6,
                by rw [hpres.send]; exact a7, by rw [hpres.send]; exact a8,
                by rw [hpres.agreed]; exact a9, by rw [hpres.agreed]; exact a10,
                by rw [hpres.recv]; exact a11, by rw [hpres.recv]; exact a12,
                by rw [hpres.recv]; exact a13, by rw [hpres.recv]; exact a14,
                by rw [hpres.recv]; exact a15, by rw [hpres.rtt_config]; exact a16,
                by rw [hpres.rtt]; exact a17, by rw [hpres.rtt]; exact a18,
                by rw [hpres.rtt]; exact a19, htm.1, htm.2.1, htm.2.2,
                by simp only [TxChecksumAndMtuOk, hpres.ends, hpres.tx_base_sum, hpres.tx_max_len]; exact a23,
                by simp only [CongestionWf, hpres.congestion]; exact a24,
                by simp only [textStart, hpres.send]; exact a25,
                inc', by rw [hslot_id_eq]; simp [cs'], by rw [hslot_id_eq]; exact hrm',
                by rw [hpres.generation]; exact hgen_pos⟩
            · -- Unchanged slot `j ≠ i`
              have hwf_j := hrows.slot_wf j rj hsj
              have hne_id := hslot_ne_nm j rj hji hsj
              exact ⟨hwf_j.1, hwf_j.2.1, hwf_j.2.2.1, hwf_j.2.2.2.1, hwf_j.2.2.2.2.1, hwf_j.2.2.2.2.2.1,
                hwf_j.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.1,
                hwf_j.2.2.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.2.2.2.1,
                hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                fun hlis => by
                  obtain ⟨hw, c0, hlast, hm, hgp⟩ := hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
                  exact ⟨hw, c0, by simp [cs', hne_id, hlast], hrm_other _ _ _ hm, hgp⟩,
                fun hft => by
                  rcases hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
                    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                     a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, c0, hlast, hm, hgp⟩
                  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                    a16, a17, a18, a19, a20, a21, a22, a23, a24, a25,
                    c0, by simp [cs', hne_id, hlast], hrm_other _ _ _ hm, hgp⟩⟩
          closed_inc_ended := fun n hn c0 hc0 hnot_own => by
            rw [hnames_iff] at hn
            have hc0_old : c0 ∈ cs n := by
              by_cases hnn : n = nm
              · subst hnn
                simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
                rcases hc0 with hci | rfl
                · rw [hcs_nm]; exact List.mem_append_left _ hci
                · exfalso
                  exact hnot_own ⟨i, row', (hslot_cases i row').mpr (Or.inl ⟨rfl, rfl⟩),
                    by rw [hpres.state]; exact hne_cl, hslot_id_eq, hrm'⟩
              · simp only [cs', hnn, ↓reduceIte] at hc0; exact hc0
            have hnot_own_old : ¬ ActiveRowOwns mem laws s l n c0 := by
              rintro ⟨j, rj, hsj, hne_j, hid, hrm_j⟩
              by_cases hji : j = i
              · subst j
                obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
                rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
                subst hid
                -- `c0` is in `init` (strictly before `inc`), so `c0` must be ended by `Linked`!
                have hnm_self : slotRecordId i row = nm := rfl
                simp only [cs', hnm_self, ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
                rcases hc0 with hci | rfl
                · have hlink := hrec_nm.2.1
                  rw [hcs_nm, List.map_append, List.map_singleton] at hlink
                  have hend_init : ∀ (bef : Option (Conn Msg)) (xs : List (Conn Msg)) (z : Conn Msg),
                      Linked bef (xs ++ [z]) → ∀ a ∈ xs, ended a.proto = true := by
                    intro bef xs z hl
                    induction xs generalizing bef with
                    | nil => intro _ ha; cases ha
                    | cons u us ih =>
                      cases us with
                      | nil =>
                        simp only [List.cons_append, List.nil_append, Linked] at hl
                        intro a ha; rw [List.mem_singleton] at ha; subst ha; exact hl.1.1
                      | cons v vs =>
                        simp only [List.cons_append, Linked] at hl
                        intro a ha
                        rcases List.mem_cons.mp ha with rfl | hrest
                        · exact hl.1.1
                        · exact ih (some u) hl.2 a hrest
                  have he := hend_init none (init.map Inc.toConn) inc.toConn hlink c0.toConn
                    (List.mem_map.mpr ⟨c0, hci, rfl⟩)
                  exact absurd he (by simp [Inc.toConn, hrm_j.not_ended])
                · exact hnot_own ⟨i, row', (hslot_cases i row').mpr (Or.inl ⟨rfl, rfl⟩),
                    by rw [hpres.state]; exact hne_cl, hslot_id_eq, hrm'⟩
              · exact hnot_own ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hji, hsj⟩),
                  hne_j, hid, hrm_other _ _ _ hrm_j⟩
            obtain ⟨he, ⟨net0, hnet0, het, how, hpa, htw, hnp, hcl, hab, hre, hao⟩, hack⟩ :=
              hrows.closed_inc_ended n hn c0 hc0_old hnot_own_old
            exact ⟨he, ⟨net0, hnet0, het, how, hpa, htw, hnp, hcl, hab, hre, hao⟩,
              fun _ =>
                let ⟨had, hfa⟩ := hack hrec_pre
                ⟨ackDeadlinesOkCalls_append_left had, finishedAckOkCalls_append_left hfa⟩⟩
          unique_tcb := fun j1 j2 r1 r2 hne hs1 hs2 hft1 hft2 => by
            rcases (hslot_cases j1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨h1, hs1⟩
            · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
              · exact absurd rfl hne
              · rw [hpres.ends]; exact hrows.unique_tcb i j2 row r2 hne hslot hs2 (hpres.state ▸ hft1) hft2
            · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
              · rw [hpres.ends]; exact hrows.unique_tcb j1 i r1 row hne hs1 hslot hft1 (hpres.state ▸ hft2)
              · exact hrows.unique_tcb j1 j2 r1 r2 hne hs1 hs2 hft1 hft2
          unique_listen := fun j1 j2 r1 r2 hne hs1 hs2 hl1 hl2 hp => by
            rcases (hslot_cases j1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨h1, hs1⟩
            · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
              · exact absurd rfl hne
              · rw [hpres.bound]; exact hrows.unique_listen i j2 row r2 hne hslot hs2 (hpres.state ▸ hl1) hl2 (hpres.ends ▸ hp)
            · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
              · rw [hpres.bound]; exact hrows.unique_listen j1 i r1 row hne hs1 hslot hl1 (hpres.state ▸ hl2) (hpres.ends ▸ hp)
              · exact hrows.unique_listen j1 j2 r1 r2 hne hs1 hs2 hl1 hl2 hp }
    -- 2. NotBeforeInv
    · refine
        { rto_floor := fun j rj c0 ha hne => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · obtain ⟨t_arm, hle, hfl⟩ := hnb.rto_floor i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
                (by rwa [← hpres.timer_retx])
              exact ⟨t_arm, Nat.le_trans hle hnow_ge, by rw [hpres.timer_retx, hpres.rtt]; exact hfl⟩
            · exact hnb.rto_floor j rj c0 ha0 hne
          persist_floor := fun j rj c0 ha hne => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · obtain ⟨t_arm, hle, hfl⟩ := hnb.persist_floor i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
                (by rwa [← hpres.timer_persist])
              exact ⟨t_arm, Nat.le_trans hle hnow_ge, by rw [hpres.timer_persist]; exact hfl⟩
            · exact hnb.persist_floor j rj c0 ha0 hne
          time_wait_exact := fun j rj c0 ha htw => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hpres.timer_tw, hinc'_proto]
              exact hnb.time_wait_exact i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.state ▸ htw)
            · exact hnb.time_wait_exact j rj c0 ha0 htw
          idle_positive_and_eligible := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hidle_pos hne
            · exact hnb.idle_positive_and_eligible j rj hsj hne
          timers_wake_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have hw0 := hnb.timers_wake_eq i row hslot
              have hw_set := hpres.timers_settled (by dsimp only; omega)
              omega
            · exact hnb.timers_wake_eq j rj hsj }
    -- 3. DueInv
    · refine
        { owed_conn_replies := fun j rj c0 ha hne => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc'_proto] at hne
              rcases hdue.owed_conn_replies i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne with h1 | h2
              · exact Or.inl (hpres.owes_mono h1)
              · exact Or.inr (by rw [hpres.cold_deferred]; exact h2)
            · exact hdue.owed_conn_replies j rj c0 ha0 hne
          active_open_syn_due := fun j rj c0 ha hss hnx => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rcases hdue.active_open_syn_due i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
                (hpres.state ▸ hss) (hpres.send ▸ hnx) with h1 | h2
              · exact Or.inl (hpres.owes_mono h1)
              · exact Or.inr (by rw [hpres.cold_deferred]; exact h2)
            · exact hdue.active_open_syn_due j rj c0 ha0 hss hnx
          ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno_ack => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc'_proto] at hidx hna hno_ack
              obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed i row inc idx rx
                ⟨hslot, hne_cl, hinc_last, hrm⟩ hidx hna hno_ack
              refine ⟨by rw [hpres.state]; exact h1, by rw [hpres.state]; exact h2,
                by rw [hpres.state]; exact h3, ?_⟩
              rcases hdisj with ⟨ha1, ho1⟩ | ⟨ha1, hcd, hdef⟩ | ⟨hta, hlt⟩
              · exact Or.inl ⟨by rw [hpres.ack_owed]; exact ha1, hpres.owes_mono ho1⟩
              · exact Or.inr (Or.inl ⟨by rw [hpres.ack_owed]; exact ha1,
                  by rw [hpres.cold_deferred]; exact hcd,
                  by rw [hslot_id_eq]; exact ackDeferredBelow_append_left hdef⟩)
              · exact Or.inr (Or.inr ⟨by rw [hpres.timer_ack]; exact hta, by rw [hpres.timer_ack]; exact hlt⟩)
            · obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno_ack
              refine ⟨h1, h2, h3, ?_⟩
              rcases hdisj with h | ⟨ha1, hcd, hdef⟩ | h
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨ha1, hcd, ackDeferredBelow_append_left hdef⟩)
              · exact Or.inr (Or.inr h)
          unacked_rto_armed := fun j rj c0 t0 ha heo => by
            rw [hfields.2.2.2.2.2.2.2.2.2.2]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc'_proto] at heo
              obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed i row inc t0 ⟨hslot, hne_cl, hinc_last, hrm⟩ heo
              refine ⟨by rw [hpres.send]; exact hlt, ?_⟩
              rcases hdisj with (ho | hcd) | hr | hfar
              · exact Or.inl (Or.inl (hpres.owes_mono ho))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
              · exact Or.inr (Or.inl (by rw [hpres.timer_retx]; exact hr))
              · exact Or.inr (Or.inr (by rw [hpres.rtt]; dsimp only; omega))
            · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
              refine ⟨hlt, ?_⟩
              rcases hdisj with h | h | hfar
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (by omega))
          zwp_armed := fun j rj c0 b ha hpw hpos => by
            rw [hfields.2.2.2.2.2.2.2.2.2.2]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc'_proto] at hpw
              obtain ⟨h1, h2⟩ := hdue.zwp_armed i row inc b ⟨hslot, hne_cl, hinc_last, hrm⟩ hpw (hpres.send ▸ hpos)
              refine ⟨fun hu => ?_, fun hu => ?_⟩
              · rcases h1 (hpres.send ▸ hu) with (ho | hcd) | hp | hfar
                · exact Or.inl (Or.inl (hpres.owes_mono ho))
                · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
                · exact Or.inr (Or.inl (by rw [hpres.timer_persist]; exact hp))
                · exact Or.inr (Or.inr (by rw [hpres.rtt]; dsimp only; omega))
              · rcases h2 (hpres.send ▸ hu) with (ho | hcd) | hr | hfar
                · exact Or.inl (Or.inl (hpres.owes_mono ho))
                · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
                · exact Or.inr (Or.inl (by rw [hpres.timer_retx]; exact hr))
                · exact Or.inr (Or.inr (by rw [hpres.rtt]; dsimp only; omega))
            · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hpos
              refine ⟨fun hu => ?_, fun hu => ?_⟩
              · rcases h1 hu with h | h | hfar
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (by omega))
              · rcases h2 hu with h | h | hfar
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (by omega))
          fin_queued_progress := fun j rj c0 ha hq => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rcases hdue.fin_queued_progress i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.send ▸ hq) with (ho | hcd) | hne
              · exact Or.inl (Or.inl (hpres.owes_mono ho))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
              · exact Or.inr (by rw [hpres.send]; exact hne)
            · exact hdue.fin_queued_progress j rj c0 ha0 hq
          pending_reset_tracked := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hpres.owes_mono (hdue.pending_reset_tracked i row hslot (hpres.reset ▸ hne))
            · exact hdue.pending_reset_tracked j rj hsj hne
          pending_report_pullable := fun j rj c0 ha hne => by
            rw [hfields.2.2.2.2.2.2.2.1]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · exact False.elim (hne hrm'.no_pending_obl)
            · exact hdue.pending_report_pullable j rj c0 ha0 hne }
  refine ⟨hRel', ?_, ?_⟩
  · intro e he' ta hta
    rw [List.mem_singleton] at he'; subst he'
    simp only [r, tcpHostForm, HostCalls.form, ev, he, tg, CallsEv.time, HostEv.time, Ev.time, Entry.time,
      Option.some.injEq] at hta
    exact hta.symm
  · intro _
    change r.Recoverable (l ++ [ev]) t
    rw [← hlat_eq]
    exact hrec hRel'

/-! ## `TcpTopRel` stepper for implementation-local `Set` calls (`CallsEv.localSetting`) -/

theorem step_local_setting {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting) (data out : Slice U8)
    (row row' : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hrec : ∀ {s0 l0 h0}, TcpTopRel mem laws config key s0 l0 h0 →
      (tcpHostForm config.receive_bytes key).Recoverable l0
        ((tcpHostForm config.receive_bytes key).latest l0))
    (heff : eff.val = max s.clock.val now.val)
    (hslot : SlotSome mem s nm.row row)
    (_hgen : row.generation = nm.generation)
    (hne_cl : row.state ≠ .Closed)
    (hfields :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      s'.reports_owed = s.reports_owed ∧ s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at ∧ s'.clock = eff)
    (hcnt_eq : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hrow_eq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      if j = nm.row then ok (some row') else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hwf : SettingWf { row with now := row'.now } row' setting)
    (hnow_ge : row.now.val ≤ row'.now.val) (hnow_le : row'.now.val ≤ eff.val)
    (hask : tcpSettingAsk setting = .setLocal)
    (hnagle : row'.nagle = row.nagle)
    (hrep_en : row'.reports.enabled = row.reports.enabled)
    (htos : row'.tos = row.tos)
    (hhl : row'.hop_limit = row.hop_limit) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev : CallsEv Msg := .localSetting t (tcpNameId nm)
    let xs : List LayerEv := [.above (.call (.Set nm setting, data, out)), .up (.answer (.Taken, out))]
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) ∧
    r.At t [ev] ∧ OnTime r l [ev] t t := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let ev : CallsEv Msg := .localSetting t (tcpNameId nm)
  let xs : List LayerEv := [.above (.call (.Set nm setting, data, out)), .up (.answer (.Taken, out))]
  have hpres := hwf.preserves
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by
    rw [heff, hRel.clock_inv.clock_eq]; exact Nat.max_comm _ _
  have hle_lat : r.latest l ≤ t := Nat.le_max_right now.val (r.latest l)
  have hlat_eq : r.latest (l ++ [ev]) = t := latest_append_eq_clock l ev now rfl
  have hthl : toHostLog (l ++ [ev]) = toHostLog l := by
    rw [toHostLog_append]; simp [toHostLog, ev]
  have hnd' : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing rfl hle_lat
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    cases owedFrom OwedState.empty l <;> simp [owedFrom, HostCalls.owedStep, ev]
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] l <;> simp [pendingReportsFrom, HostCalls.reportsStep, ev]
  have hAllow' : r.Allowed (l ++ [ev]) := by
    obtain ⟨h1, h2, h3, _⟩ := hRel.kept.allowed
    exact ⟨by rw [hthl]; exact h1, by rw [howed_eq]; exact h2, by rw [hrep_eq]; exact h3, hnd'⟩
  have hKept' : Kept r tcpReading (l ++ [ev]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨hAllow', ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]
      simp [ev, xs, CallsEv.below, tookBelow]
    · show (l ++ [ev]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]
      simp [ev, xs, CallsEv.above, tookAbove, tcpReading, hask]
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hRel.kept.up (by simp only [ev, xs, ups, CallsEv.up, tcpReading]; exact .cons ⟨_, rfl⟩ .nil)
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by simp [ev, xs, downs, CallsEv.down])
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (nm.row = j ∧ row' = rj) ∨ (j ≠ nm.row ∧ SlotSome mem s j rj) := by
    intro j rj
    constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt_eq] at hn; rw [hrow_eq j] at hr
      by_cases hji : j = nm.row
      · subst hji; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hji, ↓reduceIte] at hr; exact Or.inr ⟨hji, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · obtain ⟨n, hn, hi, _⟩ := hslot
        exact ⟨n, hcnt_eq.trans hn, hi, by rw [hrow_eq nm.row]; simp⟩
      · exact ⟨n, hcnt_eq.trans hn, hj, by rw [hrow_eq j]; simp [hne, hr]⟩
  have hslot_id_eq : slotRecordId nm.row row' = slotRecordId nm.row row := by
    simp [slotRecordId, hpres.generation]
  have hrow'_pend : rowPendingReports row' = rowPendingReports row := by
    simp [rowPendingReports, hpres.reports_close, hpres.reports_urgent, hwf.reports_urg_rem,
      hpres.reports_icmp, hpres.reports_r1]
  have hrm_row'_iff : ∀ inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) (slotRecordId nm.row row') row' inc ↔
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId nm.row row) row inc := by
    intro inc
    rw [hslot_id_eq]
    have hst_eq : row'.state = row.state := hpres.state
    constructor <;> intro hm0
    · have hm := rowMatchesInc_of_toHostLog_eq hthl.symm hm0
      exact
        { in_names := hm.in_names, not_ended := hm.not_ended, not_awaiting_rst := hm.not_awaiting_rst,
          not_pending_abort := hm.not_pending_abort, no_abort_call := hm.no_abort_call,
          no_owed_rst := hm.no_owed_rst,
          no_pending_obl := hm.no_pending_obl,
          pair_eq := fun hft => by rw [← hpres.ends]; exact hm.pair_eq (hst_eq.symm ▸ hft),
          phase_eq := by rw [hm.phase_eq]; simp [rowPhase, hst_eq, hpres.send],
          listening_eq := by rw [hm.listening_eq, hst_eq],
          listen_sync := fun hl => by
            obtain ⟨a1, a2, a3⟩ := hm.listen_sync (hst_eq.symm ▸ hl)
            exact ⟨a1, a2, by rwa [hpres.bound, hpres.ends] at a3⟩,
          live_sync := fun hft => hm.live_sync (hst_eq.symm ▸ hft),
          state_sync := fun hft => by rw [← hst_eq]; exact hm.state_sync (hst_eq.symm ▸ hft),
          fin_called_iff := fun hft => by rw [← hpres.send]; exact hm.fin_called_iff (hst_eq.symm ▸ hft),
          fin_in_closing := fun hcl => by rw [← hpres.send]; exact hm.fin_in_closing (hst_eq.symm ▸ hcl),
          fin_sent_iff := fun hft => by rw [← hpres.send]; exact hm.fin_sent_iff (hst_eq.symm ▸ hft),
          snd_sync := fun hft hlt => by rw [← hpres.send]; exact hm.snd_sync (hst_eq.symm ▸ hft) (hpres.send.symm ▸ hlt),
          unsent_syn_no_syns := fun hft heq => hm.unsent_syn_no_syns (hst_eq.symm ▸ hft) (hpres.send.symm ▸ heq),
          rcv_sync := fun hft hns => by rw [← hpres.recv]; exact hm.rcv_sync (hst_eq.symm ▸ hft) (hst_eq.symm ▸ hns),
          agreed_sync := fun hft hns => by rw [← hpres.agreed]; exact hm.agreed_sync (hst_eq.symm ▸ hft) (hst_eq.symm ▸ hns),
          our_syns_ws := hm.our_syns_ws,
          ts_sync := fun hft hon => by
            rw [← hpres.ts_recent, ← hpres.last_ack_sent, ← hpres.recv]
            exact hm.ts_sync (hst_eq.symm ▸ hft) (hpres.agreed.symm ▸ hon),
          settings_sync := by
            obtain ⟨s1, s2, s3, s4, s5⟩ := hm.settings_sync
            rw [hnagle] at s1; rw [hrep_en] at s2; rw [htos] at s3; rw [hhl] at s4; rw [hpres.opened] at s5
            exact ⟨s1, s2, s3, s4, s5⟩,
          sent_before := fun hft => by rw [textStart, ← hpres.send]; exact hm.sent_before (hst_eq.symm ▸ hft),
          written_eq := fun hft => by rw [textStart, ← hpres.send]; exact hm.written_eq (hst_eq.symm ▸ hft),
          send_buf_bytes := fun hft => by rw [textStart, ← hpres.send]; exact hm.send_buf_bytes (hst_eq.symm ▸ hft),
          recv_buf_bytes := fun hft hns => by
            rw [← hpres.recv, ← hpres.recv_cold]; exact hm.recv_buf_bytes (hst_eq.symm ▸ hft) (hst_eq.symm ▸ hns),
          recv_early_bytes := fun hft hns => by
            rw [← hpres.recv]; exact hm.recv_early_bytes (hst_eq.symm ▸ hft) (hst_eq.symm ▸ hns) }
    · exact rowMatchesInc_of_toHostLog_eq hthl
        { in_names := hm0.in_names, not_ended := hm0.not_ended, not_awaiting_rst := hm0.not_awaiting_rst,
          not_pending_abort := hm0.not_pending_abort, no_abort_call := hm0.no_abort_call,
          no_owed_rst := hm0.no_owed_rst,
          no_pending_obl := hm0.no_pending_obl,
          pair_eq := fun hft => by rw [hpres.ends]; exact hm0.pair_eq (hst_eq ▸ hft),
          phase_eq := by rw [hm0.phase_eq]; simp [rowPhase, hst_eq, hpres.send],
          listening_eq := by rw [hm0.listening_eq, hst_eq],
          listen_sync := fun hl => by
            obtain ⟨a1, a2, a3⟩ := hm0.listen_sync (hst_eq ▸ hl)
            exact ⟨a1, a2, by rw [hpres.bound, hpres.ends]; exact a3⟩,
          live_sync := fun hft => hm0.live_sync (hst_eq ▸ hft),
          state_sync := fun hft => by rw [hst_eq]; exact hm0.state_sync (hst_eq ▸ hft),
          fin_called_iff := fun hft => by rw [hpres.send]; exact hm0.fin_called_iff (hst_eq ▸ hft),
          fin_in_closing := fun hcl => by rw [hpres.send]; exact hm0.fin_in_closing (hst_eq ▸ hcl),
          fin_sent_iff := fun hft => by rw [hpres.send]; exact hm0.fin_sent_iff (hst_eq ▸ hft),
          snd_sync := fun hft hlt => by rw [hpres.send]; exact hm0.snd_sync (hst_eq ▸ hft) (hpres.send ▸ hlt),
          unsent_syn_no_syns := fun hft heq => hm0.unsent_syn_no_syns (hst_eq ▸ hft) (hpres.send ▸ heq),
          rcv_sync := fun hft hns => by rw [hpres.recv]; exact hm0.rcv_sync (hst_eq ▸ hft) (hst_eq ▸ hns),
          agreed_sync := fun hft hns => by rw [hpres.agreed]; exact hm0.agreed_sync (hst_eq ▸ hft) (hst_eq ▸ hns),
          our_syns_ws := hm0.our_syns_ws,
          ts_sync := fun hft hon => by
            rw [hpres.ts_recent, hpres.last_ack_sent, hpres.recv]
            exact hm0.ts_sync (hst_eq ▸ hft) (hpres.agreed ▸ hon),
          settings_sync := by
            obtain ⟨s1, s2, s3, s4, s5⟩ := hm0.settings_sync
            rw [hnagle, hrep_en, htos, hhl, hpres.opened]
            exact ⟨s1, s2, s3, s4, s5⟩,
          sent_before := fun hft => by rw [textStart, hpres.send]; exact hm0.sent_before (hst_eq ▸ hft),
          written_eq := fun hft => by rw [textStart, hpres.send]; exact hm0.written_eq (hst_eq ▸ hft),
          send_buf_bytes := fun hft => by rw [textStart, hpres.send]; exact hm0.send_buf_bytes (hst_eq ▸ hft),
          recv_buf_bytes := fun hft hns => by
            rw [hpres.recv, hpres.recv_cold]; exact hm0.recv_buf_bytes (hst_eq ▸ hft) (hst_eq ▸ hns),
          recv_early_bytes := fun hft hns => by
            rw [hpres.recv]; exact hm0.recv_early_bytes (hst_eq ▸ hft) (hst_eq ▸ hns) }
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hrec_pre := hrec hRel
  have hRel' : TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) := by
    refine
      { kept := hKept'
        clock_inv :=
          { key_eq := hfields.2.2.2.1.trans hRel.clock_inv.key_eq
            non_decreasing := hnd'
            clock_eq := by rw [hfields.2.2.2.2.2.2.2.2.2.2, hlat_eq, ht_eq_eff]
            host_time_le := fun e he' ta hta => by
              rw [hthl] at he'; rw [hfields.2.2.2.2.2.2.2.2.2.2]
              exact Nat.le_trans (hRel.clock_inv.host_time_le e he' ta hta) hclk_le
            owed_cap_pos := by rw [hfields.1]; exact hRel.clock_inv.owed_cap_pos
            owed_cap_ok := by rw [hfields.1]; exact hRel.clock_inv.owed_cap_ok
            owed_len_le := by rw [hfields.1, hfields.2.2.1]; exact hRel.clock_inv.owed_len_le
            owed_start_lt := by rw [hfields.1, hfields.2.1]; exact hRel.clock_inv.owed_start_lt
            turn_bound := fun n hn hpos => by
              rw [hfields.2.2.2.2.1]; exact hRel.clock_inv.turn_bound n (hcnt_eq.symm.trans hn) hpos
            deferred_clock := fun hne => by
              rw [hfields.2.2.2.2.2.2.2.2.2.1, hfields.2.2.2.2.2.2.2.2.2.2]
              exact Nat.le_trans (hRel.clock_inv.deferred_clock (by rwa [← hfields.2.2.2.2.2.2.2.2.1])) hclk_le
            row_now_le := fun j rj hsj => by
              rw [hfields.2.2.2.2.2.2.2.2.2.2]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact hnow_le
              · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hsj) hclk_le }
        host_queue :=
          { owed_match := by
              rw [howed_eq]
              obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hRel.host_queue.owed_match
              refine ⟨ost, h1, by rw [hfields.2.2.1]; exact h2,
                fun k hk => by rw [hfields.1, hfields.2.1]; exact h3 k (by rwa [← hfields.2.2.1]), h4, ?_, ?_⟩
              · intro n entry hmem
                obtain ⟨j, rj, ends, sq, tos, hop, hsj, hid, hrst, hm⟩ := h5 n entry hmem
                by_cases hji : j = nm.row
                · subst hji
                  obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
                  rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
                  exact ⟨nm.row, row', ends, sq, tos, hop, (hslot_cases nm.row row').mpr (Or.inl ⟨rfl, rfl⟩),
                    by rwa [hslot_id_eq], by rw [hpres.reset]; exact hrst, hm⟩
                · exact ⟨j, rj, ends, sq, tos, hop, (hslot_cases j rj).mpr (Or.inr ⟨hji, hsj⟩), hid, hrst, hm⟩
              · intro j rj ends sq tos hop hsj hrst
                rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hslot_id_eq]; exact h6 nm.row row ends sq tos hop hslot (by rwa [← hpres.reset])
                · exact h6 j rj ends sq tos hop hsj hrst
            deferred_rows_sync := fun ⟨j, rj, hsj, hst, hcd⟩ => by
              rw [hfields.2.2.2.2.2.2.2.2.1]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact hRel.host_queue.deferred_rows_sync ⟨nm.row, row, hslot, by rwa [← hpres.state], by rwa [← hpres.cold_deferred]⟩
              · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hsj, hst, hcd⟩
            deferred_owed_imp := fun hne => by
              rw [hfields.2.2.1]; exact hRel.host_queue.deferred_owed_imp (by rwa [← hfields.2.2.2.2.2.2.2.2.1])
            deferred_mask_bits := by rw [hfields.2.2.2.2.2.2.2.2.1]; exact hRel.host_queue.deferred_mask_bits
            deferred_at_far := fun hz => by
              rw [hfields.2.2.2.2.2.2.2.2.2.1]; exact hRel.host_queue.deferred_at_far (by rwa [← hfields.2.2.2.2.2.2.2.2.1])
            reports_owed_sound := fun hf j rj hsj => by
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hpres.reports_pending]
                exact hRel.host_queue.reports_owed_sound (by rwa [← hfields.2.2.2.2.2.2.2.1]) nm.row row hslot
              · exact hRel.host_queue.reports_owed_sound (by rwa [← hfields.2.2.2.2.2.2.2.1]) j rj hsj
            pending_reports_match := by
              rw [hrep_eq]
              obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hRel.host_queue.pending_reports_match
              refine ⟨prs, h1, hnd_p, ?_, ?_⟩
              · intro j rj hsj
                rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hpres.reports_pending, hrow'_pend]; exact h2 nm.row row hslot
                · exact h2 j rj hsj
              · intro n rep
                rw [h3 n rep]
                constructor
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  by_cases hji : j = nm.row
                  · subst hji
                    obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
                    rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
                    exact ⟨nm.row, row', (hslot_cases nm.row row').mpr (Or.inl ⟨rfl, rfl⟩),
                      by rwa [hslot_id_eq], by rwa [hrow'_pend]⟩
                  · exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hji, hsj⟩), hid, hrp⟩
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                  · rw [hslot_id_eq] at hid; rw [hrow'_pend] at hrp
                    exact ⟨nm.row, row, hslot, hid, hrp⟩
                  · exact ⟨j, rj, hsj, hid, hrp⟩ }
        witness := ?_ }
    have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s' cs (l ++ [ev]) j rj c0 →
        (nm.row = j ∧ row' = rj ∧ ActiveRowInc mem laws s cs l nm.row row c0) ∨
        (j ≠ nm.row ∧ ActiveRowInc mem laws s cs l j rj c0) := by
      rintro j rj c0 ⟨hsj, hne, hlast, hrm0⟩
      rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hji, hsj⟩
      · exact Or.inl ⟨rfl, rfl, hslot, hpres.state ▸ hne, by rwa [hslot_id_eq] at hlast, (hrm_row'_iff c0).mp hrm0⟩
      · exact Or.inr ⟨hji, hsj, hne, hlast,
          rowMatchesInc_of_toHostLog_eq hthl.symm hrm0⟩
    refine ⟨cs, by rw [hthl]; exact hreads, ?_, ?_, ?_⟩
    · refine
        { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt_eq.trans h1, h2⟩
          gen_mono := fun j rj g hsj hmem => by
            rw [hthl] at hmem
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.generation]; exact hrows.gen_mono nm.row row g hslot hmem
            · exact hrows.gen_mono j rj g hsj hmem
          cold_mask_sound := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hwf.cold_mask_sound
            · exact hrows.cold_mask_sound j rj hsj
          live_no_reset := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.reset]; exact hrows.live_no_reset nm.row row hslot (by rw [← hpres.state]; exact hne)
            · exact hrows.live_no_reset j rj hsj hne
          reopen_no_syn_data := fun n hn c0 hc0 y m hcar => by
            rw [hthl] at hn
            exact hrows.reopen_no_syn_data n hn c0 hc0 y m hcar
          all_syns_ws := fun n hn c0 hc0 hnc => by
            rw [hthl] at hn
            exact hrows.all_syns_ws n hn c0 hc0 hnc
          slot_wf := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have hwf_i := hrows.slot_wf nm.row row hslot
              have hst_eq : row'.state = row.state := hpres.state
              exact ⟨by rw [hpres.recv]; exact hwf_i.1,
                by rw [hpres.send]; exact hwf_i.2.1,
                by rw [hpres.recv]; exact hwf_i.2.2.1,
                by rw [hpres.send]; exact hwf_i.2.2.2.1,
                by rw [hpres.recv]; exact hwf_i.2.2.2.2.1,
                by rw [hpres.sacked]; exact hwf_i.2.2.2.2.2.1,
                by simp only [TcpLayerSackInv.SackBoardInv, hpres.sacked, hpres.send]; exact hwf_i.2.2.2.2.2.2.1,
                by rw [hpres.recv]; exact hwf_i.2.2.2.2.2.2.2.1,
                hwf.ack_delay_le, hwf.challenge_le, hwf.keep_alive_ms, hwf.user_timeout_ms, hwf.idle_off_iff,
                fun hcl => absurd (hst_eq ▸ hcl) hne_cl,
                fun hlis => by
                  obtain ⟨-, c0, hlast, hm, hgp⟩ := hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hst_eq ▸ hlis)
                  exact ⟨hwf.listen_wake hlis, c0, by rw [hslot_id_eq]; exact hlast,
                    (hrm_row'_iff c0).mpr hm, by rw [hpres.generation]; exact hgp⟩,
                fun hft => by
                  rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hst_eq ▸ hft) with
                    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                     a16, a17, a18, a19, _, _, _, a23, a24, a25, c0, hlast, hm, hgp⟩
                  have htm := hwf.idle_times_le hft
                  exact ⟨by rw [hpres.send]; exact a1, by rw [hpres.send]; exact a2,
                    by rw [hpres.send]; exact a3, by rw [hpres.send]; exact a4,
                    by rw [hpres.send]; exact a5, by rw [hpres.send]; exact a6,
                    by rw [hpres.send]; exact a7, by rw [hpres.send]; exact a8,
                    by rw [hpres.agreed]; exact a9, by rw [hpres.agreed]; exact a10,
                    by rw [hpres.recv]; exact a11, by rw [hpres.recv]; exact a12,
                    by rw [hpres.recv]; exact a13, by rw [hpres.recv]; exact a14,
                    by rw [hpres.recv]; exact a15, by rw [hpres.rtt_config]; exact a16,
                    by rw [hpres.rtt]; exact a17, by rw [hpres.rtt]; exact a18,
                    by rw [hpres.rtt]; exact a19, htm.1, htm.2.1, htm.2.2,
                    by simp only [TxChecksumAndMtuOk, hpres.ends, hpres.tx_base_sum, hpres.tx_max_len]; exact a23,
                    by simp only [CongestionWf, hpres.congestion]; exact a24,
                    by simp only [textStart, hpres.send]; exact a25,
                    c0, by rw [hslot_id_eq]; exact hlast, (hrm_row'_iff c0).mpr hm,
                    by rw [hpres.generation]; exact hgp⟩⟩
            · have hwf_j := hrows.slot_wf j rj hsj
              exact ⟨hwf_j.1, hwf_j.2.1, hwf_j.2.2.1, hwf_j.2.2.2.1, hwf_j.2.2.2.2.1, hwf_j.2.2.2.2.2.1,
                hwf_j.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.1,
                hwf_j.2.2.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.2.2.2.1,
                hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                fun hlis => by
                  obtain ⟨hw, c0, hlast, hm, hgp⟩ := hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
                  exact ⟨hw, c0, hlast, rowMatchesInc_of_toHostLog_eq hthl hm, hgp⟩,
                fun hft => by
                  rcases hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
                    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                     a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, c0, hlast, hm, hgp⟩
                  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                    a16, a17, a18, a19, a20, a21, a22, a23, a24, a25,
                    c0, hlast, rowMatchesInc_of_toHostLog_eq hthl hm, hgp⟩⟩
          closed_inc_ended := fun n hn c0 hc0 hnot_own => by
            rw [hthl] at hn
            have hnot_own_old : ¬ ActiveRowOwns mem laws s l n c0 := by
              rintro ⟨j, rj, hsj, hne_j, hid, hm_j⟩
              by_cases hji : j = nm.row
              · subst hji
                obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
                rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
                subst hid
                exact hnot_own ⟨nm.row, row', (hslot_cases nm.row row').mpr (Or.inl ⟨rfl, rfl⟩),
                  by rw [hpres.state]; exact hne_j, hslot_id_eq, by rw [← hslot_id_eq]; exact (hrm_row'_iff c0).mpr hm_j⟩
              · exact hnot_own ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hji, hsj⟩), hne_j, hid,
                  rowMatchesInc_of_toHostLog_eq hthl hm_j⟩
            obtain ⟨he, ⟨net0, hnet0, het, how, hpa, htw, hnp, hcl, hab, hre, hao⟩, hack⟩ :=
              hrows.closed_inc_ended n hn c0 hc0 hnot_own_old
            exact ⟨he, ⟨net0, hnet0, het, how, hpa, htw, hnp, hcl, hab, hre, hao⟩,
              fun _ =>
                let ⟨had, hfa⟩ := hack hrec_pre
                ⟨ackDeadlinesOkCalls_append_left had, finishedAckOkCalls_append_left hfa⟩⟩
          unique_tcb := fun j1 j2 r1 r2 hne hs1 hs2 hft1 hft2 => by
            rcases (hslot_cases j1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1⟩
            · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
              · exact absurd rfl hne
              · rw [hpres.ends]; exact hrows.unique_tcb nm.row j2 row r2 hne hslot hs2 (hpres.state ▸ hft1) hft2
            · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
              · rw [hpres.ends]; exact hrows.unique_tcb j1 nm.row r1 row hne hs1 hslot hft1 (hpres.state ▸ hft2)
              · exact hrows.unique_tcb j1 j2 r1 r2 hne hs1 hs2 hft1 hft2
          unique_listen := fun j1 j2 r1 r2 hne hs1 hs2 hl1 hl2 hp => by
            rcases (hslot_cases j1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1⟩
            · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
              · exact absurd rfl hne
              · rw [hpres.bound]; exact hrows.unique_listen nm.row j2 row r2 hne hslot hs2 (hpres.state ▸ hl1) hl2 (hpres.ends ▸ hp)
            · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
              · rw [hpres.bound]; exact hrows.unique_listen j1 nm.row r1 row hne hs1 hslot hl1 (hpres.state ▸ hl2) (hpres.ends ▸ hp)
              · exact hrows.unique_listen j1 j2 r1 r2 hne hs1 hs2 hl1 hl2 hp }
    · refine
        { rto_floor := fun j rj c0 ha hne => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · obtain ⟨t_arm, hle, hfl⟩ := hnb.rto_floor nm.row row c0 ha0 (by rwa [← hpres.timer_retx])
              exact ⟨t_arm, Nat.le_trans hle hnow_ge, by rw [hpres.timer_retx, hpres.rtt]; exact hfl⟩
            · exact hnb.rto_floor j rj c0 ha0 hne
          persist_floor := fun j rj c0 ha hne => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · obtain ⟨t_arm, hle, hfl⟩ := hnb.persist_floor nm.row row c0 ha0 (by rwa [← hpres.timer_persist])
              exact ⟨t_arm, Nat.le_trans hle hnow_ge, by rw [hpres.timer_persist]; exact hfl⟩
            · exact hnb.persist_floor j rj c0 ha0 hne
          time_wait_exact := fun j rj c0 ha htw => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · rw [hpres.timer_tw]; exact hnb.time_wait_exact nm.row row c0 ha0 (hpres.state ▸ htw)
            · exact hnb.time_wait_exact j rj c0 ha0 htw
          idle_positive_and_eligible := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hwf.idle_pos_elig hne
            · exact hnb.idle_positive_and_eligible j rj hsj hne
          timers_wake_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have hw0 := hnb.timers_wake_eq nm.row row hslot
              have hw_set := hpres.timers_settled (by dsimp only; omega)
              omega
            · exact hnb.timers_wake_eq j rj hsj }
    · refine
        { owed_conn_replies := fun j rj c0 ha hne => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · rcases hdue.owed_conn_replies nm.row row c0 ha0 hne with h1 | h2
              · exact Or.inl (hpres.owes_mono h1)
              · exact Or.inr (by rw [hpres.cold_deferred]; exact h2)
            · exact hdue.owed_conn_replies j rj c0 ha0 hne
          active_open_syn_due := fun j rj c0 ha hss hnx => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · rcases hdue.active_open_syn_due nm.row row c0 ha0 (hpres.state ▸ hss) (hpres.send ▸ hnx) with h1 | h2
              · exact Or.inl (hpres.owes_mono h1)
              · exact Or.inr (by rw [hpres.cold_deferred]; exact h2)
            · exact hdue.active_open_syn_due j rj c0 ha0 hss hnx
          ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno_ack => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed nm.row row c0 idx rx ha0 hidx hna hno_ack
              refine ⟨by rw [hpres.state]; exact h1, by rw [hpres.state]; exact h2,
                by rw [hpres.state]; exact h3, ?_⟩
              rcases hdisj with ⟨ha1, ho1⟩ | ⟨ha1, hcd, hdef⟩ | ⟨hta, hlt⟩
              · exact Or.inl ⟨by rw [hpres.ack_owed]; exact ha1, hpres.owes_mono ho1⟩
              · exact Or.inr (Or.inl ⟨by rw [hpres.ack_owed]; exact ha1,
                  by rw [hpres.cold_deferred]; exact hcd,
                  by rw [hslot_id_eq]; exact ackDeferredBelow_append_left hdef⟩)
              · exact Or.inr (Or.inr ⟨by rw [hpres.timer_ack]; exact hta, by rw [hpres.timer_ack]; exact hlt⟩)
            · obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno_ack
              refine ⟨h1, h2, h3, ?_⟩
              rcases hdisj with h | ⟨ha1, hcd, hdef⟩ | h
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨ha1, hcd, ackDeferredBelow_append_left hdef⟩)
              · exact Or.inr (Or.inr h)
          unacked_rto_armed := fun j rj c0 t0 ha heo => by
            rw [hfields.2.2.2.2.2.2.2.2.2.2]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed nm.row row c0 t0 ha0 heo
              refine ⟨by rw [hpres.send]; exact hlt, ?_⟩
              rcases hdisj with (ho | hcd) | hr | hfar
              · exact Or.inl (Or.inl (hpres.owes_mono ho))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
              · exact Or.inr (Or.inl (by rw [hpres.timer_retx]; exact hr))
              · exact Or.inr (Or.inr (by rw [hpres.rtt]; dsimp only; omega))
            · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
              refine ⟨hlt, ?_⟩
              rcases hdisj with h | h | hfar
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (by omega))
          zwp_armed := fun j rj c0 b ha hpw hpos => by
            rw [hfields.2.2.2.2.2.2.2.2.2.2]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · obtain ⟨h1, h2⟩ := hdue.zwp_armed nm.row row c0 b ha0 hpw (hpres.send ▸ hpos)
              refine ⟨fun hu => ?_, fun hu => ?_⟩
              · rcases h1 (hpres.send ▸ hu) with (ho | hcd) | hp | hfar
                · exact Or.inl (Or.inl (hpres.owes_mono ho))
                · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
                · exact Or.inr (Or.inl (by rw [hpres.timer_persist]; exact hp))
                · exact Or.inr (Or.inr (by rw [hpres.rtt]; dsimp only; omega))
              · rcases h2 (hpres.send ▸ hu) with (ho | hcd) | hr | hfar
                · exact Or.inl (Or.inl (hpres.owes_mono ho))
                · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
                · exact Or.inr (Or.inl (by rw [hpres.timer_retx]; exact hr))
                · exact Or.inr (Or.inr (by rw [hpres.rtt]; dsimp only; omega))
            · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hpos
              refine ⟨fun hu => ?_, fun hu => ?_⟩
              · rcases h1 hu with h | h | hfar
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (by omega))
              · rcases h2 hu with h | h | hfar
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (by omega))
          fin_queued_progress := fun j rj c0 ha hq => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · rcases hdue.fin_queued_progress nm.row row c0 ha0 (hpres.send ▸ hq) with (ho | hcd) | hne
              · exact Or.inl (Or.inl (hpres.owes_mono ho))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
              · exact Or.inr (by rw [hpres.send]; exact hne)
            · exact hdue.fin_queued_progress j rj c0 ha0 hq
          pending_reset_tracked := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hpres.owes_mono (hdue.pending_reset_tracked nm.row row hslot (hpres.reset ▸ hne))
            · exact hdue.pending_reset_tracked j rj hsj hne
          pending_report_pullable := fun j rj c0 ha hne => by
            rw [hfields.2.2.2.2.2.2.2.1]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha0⟩ | ⟨-, ha0⟩
            · exact False.elim (hne ha0.2.2.2.no_pending_obl)
            · exact hdue.pending_report_pullable j rj c0 ha0 hne }
  refine ⟨hRel', ?_, ?_⟩
  · intro e he' ta hta
    rw [List.mem_singleton] at he'; subst he'
    simp only [r, tcpHostForm, HostCalls.form, ev, CallsEv.time, Option.some.injEq] at hta
    exact hta.symm
  · intro _
    change r.Recoverable (l ++ [ev]) t
    rw [← hlat_eq]
    exact hrec hRel'

/-! ## Complete `Phase1Handshake.call_status` -/

theorem call_status_impl {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data out : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h)
    (hrec : ∀ {s0 l0 h0}, TcpTopRel mem laws config key s0 l0 h0 →
      (tcpHostForm config.receive_bytes key).Recoverable l0
        ((tcpHostForm config.receive_bytes key).latest l0)) :
    CallObl mem laws config key s l h now (.Status nm, data, out) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ans, hans, hcases⟩ := host_status_spec laws.rows s1 nm
  rcases hcases with ⟨row, ho, hgen, hne_cl, st, _, rfl⟩ | ⟨href, _⟩
  · -- Live row: emit `.host (.conn (tcpNameId nm) ⟨none, none, .entry (.user t .status)⟩)`
    obtain ⟨cs, _, hrows, hnb, _⟩ := hRel.witness
    obtain ⟨n, hn, _⟩ := hrows.count_ok
    have hlt : nm.row.val < n.val := by
      by_contra hge
      have hnone := laws.rows.2.2.1 s.rows n nm.row hn (by omega)
      rw [ho] at hnone; cases ok_inj hnone
    have hslot : SlotSome mem s nm.row row := ⟨n, hn, hlt, ho⟩
    have hwf_i := hrows.slot_wf nm.row row hslot
    have hnm_eq : slotRecordId nm.row row = tcpNameId nm := by
      unfold slotRecordId; rw [hgen]
    have hcall : (tcpHostApi mem).call s now (.Status nm, data, out) =
        ok ((.Status st, out), s1) :=
      tcpHostApi_call_eq (by
        unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
        have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
        rw [hs1, hans, bind_ok])
    have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
    obtain ⟨hRel', hAt, hOT⟩ := step_status_or_setting_conn (s' := s1)
      (xs := [.above (.call (.Status nm, data, out)), .up (.answer (.Status st, out))])
      now eff nm.row row row .status hRel hrec heff hslot hne_cl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl
      (fun j => by by_cases hji : j = nm.row <;> simp [hji, s1, ho])
      (settingPreserves_refl row)
      rfl
      (hrows.cold_mask_sound nm.row row hslot)
      (Nat.le_refl _) (Nat.le_trans (hRel.clock_inv.row_now_le nm.row row hslot) hclk_le)
      hwf_i.2.2.2.2.2.2.2.2.1
      hwf_i.2.2.2.2.2.2.2.2.2.1
      hwf_i.2.2.2.2.2.2.2.2.2.2.1
      hwf_i.2.2.2.2.2.2.2.2.2.2.2.1
      hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.1
      (fun hlis => (hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis).1)
      (fun hft => by
        rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, t1, t2, t3, _⟩
        exact ⟨t1, t2, t3⟩)
      (hnb.idle_positive_and_eligible nm.row row hslot)
      trivial
      (fun tr h1 h2 h3 h4 => by
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold nagleOn; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h1
        · unfold reportsOn; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h2
        · unfold diffservNow; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h3
        · unfold ttlNow; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h4)
      (by simp [tookBelow])
      (by simp [tookAbove, tcpReading, hnm_eq, UserCall.toAsk])
      (by simp only [ups, HostEv.up, Tagged.up, TcpProtoSpec.Ev.up, tcpReading]; exact .cons ⟨_, rfl⟩ .nil)
      (by simp [downs])
    exact ⟨(.Status st, out), s1, _, hcall, hRel', hAt, hOT⟩
  · exact call_status_refused now nm data out hRel href

/-! ## Complete `Phase1Handshake.call_set` -/

theorem call_set_impl {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting) (data out : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h)
    (hrec : ∀ {s0 l0 h0}, TcpTopRel mem laws config key s0 l0 h0 →
      (tcpHostForm config.receive_bytes key).Recoverable l0
        ((tcpHostForm config.receive_bytes key).latest l0)) :
    CallObl mem laws config key s l h now (.Set nm setting, data, out) := by
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s.rows nm.row
  cases o with
  | none =>
    exact call_set_refused now nm setting data out hRel (Or.inl ho)
  | some row =>
    by_cases hbad : row.generation ≠ nm.generation ∨ row.state = .Closed
    · exact call_set_refused now nm setting data out hRel (Or.inr ⟨row, ho, hbad⟩)
    · push Not at hbad
      obtain ⟨hgen, hne_cl⟩ := hbad
      obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
      let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
      obtain ⟨cs, _, hrows, hnb, _⟩ := hRel.witness
      obtain ⟨n, hn, _⟩ := hrows.count_ok
      have hlt : nm.row.val < n.val := by
        by_contra hge
        have hnone := laws.rows.2.2.1 s.rows n nm.row hn (by omega)
        rw [ho] at hnone; cases ok_inj hnone
      have hslot : SlotSome mem s nm.row row := ⟨n, hn, hlt, ho⟩
      have hwf_i := hrows.slot_wf nm.row row hslot
      have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
      have hnow_row_le : row.now.val ≤ eff.val := Nat.le_trans (hRel.clock_inv.row_now_le nm.row row hslot) hclk_le
      let i_now : U64 := if eff > row.now then eff else row.now
      have hi_now_eq : (if eff > row.now then ok eff else ok row.now) = ok i_now := by
        dsimp only [i_now]; split <;> rfl
      have hnow_ge : row.now.val ≤ i_now.val := by
        dsimp only [i_now]; split <;> scalar_tac
      have hnow_le : i_now.val ≤ eff.val := by
        dsimp only [i_now]; split <;> scalar_tac
      let row_now : conn.Conn Bf Rn := { row with now := i_now }
      obtain ⟨row1, happly, hwf1⟩ := apply_setting_wf
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row_now setting
        (hrows.cold_mask_sound nm.row row hslot)
        hwf_i.2.2.2.2.2.2.2.2.1
        hwf_i.2.2.2.2.2.2.2.2.2.1
        hwf_i.2.2.2.2.2.2.2.2.2.2.1
        hwf_i.2.2.2.2.2.2.2.2.2.2.2.1
        hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.1
        (fun hlis => (hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis).1)
        (hnb.timers_wake_eq nm.row row hslot)
        (fun hft => by
          rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, t1, t2, t3, _⟩
          exact ⟨Nat.le_trans t1 hnow_ge, Nat.le_trans t2 hnow_ge, Nat.le_trans t3 hnow_ge⟩)
        (fun hne =>
          let ⟨he, ta, hta, hlt'⟩ := hnb.idle_positive_and_eligible nm.row row hslot hne
          ⟨he, ta, Nat.le_trans hta hnow_ge, hlt'⟩)
      have hset_res : Tcp.host_set mem s1 eff nm setting = ok (.Taken, { s1 with rows := back (some row1) }) := by
        unfold Tcp.host_set
        have hmut1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s1.rows nm.row = ok (some row, back) := hmut
        have hne_gen : (row.generation != nm.generation) = false := by simp [hgen]
        rw [hmut1, bind_ok]
        simp only [uncurry_apply_pair]
        cases hst : row.state with
        | Closed => exact absurd hst hne_cl
        | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
          simp only [hst, bind_ok, hne_gen, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          rw [← hst]
          simp only [hi_now_eq, bind_ok, show ({ row with now := i_now } : conn.Conn Bf Rn) = row_now from rfl, happly]
      have hcall : (tcpHostApi mem).call s now (.Set nm setting, data, out) =
          ok ((.Taken, out), { s1 with rows := back (some row1) }) :=
        tcpHostApi_call_eq (by
          unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
          have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
          rw [hs1, hset_res, bind_ok]; simp only [uncurry_apply_pair])
      obtain ⟨hcnt', hrow'⟩ := laws.rows.2.1 s.rows nm.row row back hmut row1
      have hrow1_now : row1.now = i_now := hwf1.preserves.now
      have hnm_eq : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [hgen]
      -- Dispatch: implementation-local (`tcpSettingAsk setting = .setLocal`) vs RFC-visible `UserCall`
      have hdispatch_rfc : ∀ (uc : UserCall),
          IsStatusOrSetting uc →
          uc ≠ .status →
          uc.toAsk = tcpSettingAsk setting →
          (∀ (tr : List (Entry Msg)),
            nagleOn tcpEndpointConfig tr = (match row.nagle with | .On => true | .Off => false) →
            reportsOn tcpEndpointConfig tr = (match row.reports.enabled with | .On => true | .Off => false) →
            diffservNow tcpEndpointConfig tr = row.tos.val / 4 →
            ttlNow tcpEndpointConfig tr = (match row.hop_limit with | none => tcpEndpointConfig.ttl | some v => v.val) →
            let t := (tcpHostForm config.receive_bytes key).clock l now
            nagleOn tcpEndpointConfig (tr ++ [.user t uc]) = (match row1.nagle with | .On => true | .Off => false) ∧
            reportsOn tcpEndpointConfig (tr ++ [.user t uc]) = (match row1.reports.enabled with | .On => true | .Off => false) ∧
            diffservNow tcpEndpointConfig (tr ++ [.user t uc]) = row1.tos.val / 4 ∧
            ttlNow tcpEndpointConfig (tr ++ [.user t uc]) = (match row1.hop_limit with | none => tcpEndpointConfig.ttl | some v => v.val)) →
          CallObl mem laws config key s l h now (.Set nm setting, data, out) := by
        intro uc huc hne_stat htoask hsyn
        obtain ⟨hRel', hAt, hOT⟩ := step_status_or_setting_conn
          (s' := { s1 with rows := back (some row1) })
          (xs := [.above (.call (.Set nm setting, data, out)), .up (.answer (.Taken, out))])
          now eff nm.row row row1 uc hRel hrec heff hslot hne_cl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          hcnt' hrow'
          (by simpa [row_now, hrow1_now] using hwf1.preserves)
          hwf1.reports_urg_rem
          hwf1.cold_mask_sound
          (by rw [hrow1_now]; exact hnow_ge) (by rw [hrow1_now]; exact hnow_le)
          hwf1.ack_delay_le hwf1.challenge_le hwf1.keep_alive_ms hwf1.user_timeout_ms
          hwf1.idle_off_iff hwf1.listen_wake hwf1.idle_times_le hwf1.idle_pos_elig
          huc hsyn
          (by simp [tookBelow])
          (by simp [tookAbove, tcpReading, hnm_eq, htoask])
          (by
            have hup_uc : (HostEv.conn (Message := Msg) (slotRecordId nm.row row)
                ⟨none, none, .entry (.user ((tcpHostForm config.receive_bytes key).clock l now) uc)⟩).up =
                [.user (slotRecordId nm.row row) .taken] := by
              cases uc <;> simp [IsStatusOrSetting] at huc
              · exact absurd rfl hne_stat
              all_goals rfl
            rw [hup_uc]
            simp only [ups, tcpReading]
            exact .cons ⟨_, rfl⟩ .nil)
          (by simp [downs])
        exact ⟨(.Taken, out), { s1 with rows := back (some row1) }, _, hcall, hRel', hAt, hOT⟩
      have hdispatch_local :
          tcpSettingAsk setting = .setLocal →
          row1.nagle = row.nagle → row1.reports.enabled = row.reports.enabled →
          row1.tos = row.tos → row1.hop_limit = row.hop_limit →
          CallObl mem laws config key s l h now (.Set nm setting, data, out) := by
        intro hask hn hr ht hhl
        obtain ⟨hRel', hAt, hOT⟩ := step_local_setting
          (s' := { s1 with rows := back (some row1) })
          now eff nm setting data out row row1
          hRel hrec heff hslot hgen hne_cl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          hcnt' hrow' (by simpa [row_now, hrow1_now] using hwf1)
          (by rw [hrow1_now]; exact hnow_ge) (by rw [hrow1_now]; exact hnow_le)
          hask hn hr ht hhl
        exact ⟨(.Taken, out), { s1 with rows := back (some row1) }, _, hcall, hRel', hAt, hOT⟩
      cases setting with
      | Nagle on =>
        exact hdispatch_rfc (.setNagle on) trivial (by simp) rfl (fun tr _ h2 h3 h4 => by
          refine ⟨?_, ?_, ?_, ?_⟩
          · unfold nagleOn; rw [lastCall_snoc_some _ _ _ _ on rfl, hwf1.nagle_eq]; cases on <;> rfl
          · unfold reportsOn; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h2
          · unfold diffservNow; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h3
          · unfold ttlNow; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h4)
      | R2Ms ms =>
        exact hdispatch_rfc (.setR2 (if ms.val = U64.max then none else some (.elapsed ms.val))) trivial (by simp) rfl
          (fun tr h1 h2 h3 h4 => by
            refine ⟨?_, ?_, ?_, ?_⟩
            · unfold nagleOn; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
            · unfold reportsOn; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h2
            · unfold diffservNow; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h3
            · unfold ttlNow; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h4)
      | UserTimeoutMs ms =>
        exact hdispatch_rfc (.setUserTimeout (if ms.val = U64.max then none else some (tcpClampIdleMs ms.val))) trivial (by simp) rfl
          (fun tr h1 h2 h3 h4 => by
            refine ⟨?_, ?_, ?_, ?_⟩
            · unfold nagleOn; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
            · unfold reportsOn; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h2
            · unfold diffservNow; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h3
            · unfold ttlNow; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h4)
      | KeepAliveMs ms =>
        by_cases hmax : ms.val = U64.max
        · exact hdispatch_rfc (.setKeepAlive false U64.max) trivial (by simp) (by simp [tcpSettingAsk, hmax, UserCall.toAsk])
            (fun tr h1 h2 h3 h4 => by
              refine ⟨?_, ?_, ?_, ?_⟩
              · unfold nagleOn; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
              · unfold reportsOn; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h2
              · unfold diffservNow; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h3
              · unfold ttlNow; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h4)
        · exact hdispatch_rfc (.setKeepAlive true (tcpClampIdleMs ms.val)) trivial (by simp) (by simp [tcpSettingAsk, hmax, UserCall.toAsk])
            (fun tr h1 h2 h3 h4 => by
              refine ⟨?_, ?_, ?_, ?_⟩
              · unfold nagleOn; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
              · unfold reportsOn; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h2
              · unfold diffservNow; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h3
              · unfold ttlNow; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h4)
      | Reports on =>
        exact hdispatch_rfc (.setReports on) trivial (by simp) rfl (fun tr h1 _ h3 h4 => by
          refine ⟨?_, ?_, ?_, ?_⟩
          · unfold nagleOn; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
          · unfold reportsOn; rw [lastCall_snoc_some _ _ _ _ on rfl, hwf1.reports_en_eq]; cases on <;> rfl
          · unfold diffservNow; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h3
          · unfold ttlNow; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h4)
      | Tos v =>
        exact hdispatch_rfc (.setDiffserv (v.val / 4)) trivial (by simp) rfl (fun tr h1 h2 _ h4 => by
          refine ⟨?_, ?_, ?_, ?_⟩
          · unfold nagleOn; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
          · unfold reportsOn; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h2
          · unfold diffservNow; rw [lastCall_snoc_some _ _ _ _ (v.val / 4) rfl, hwf1.tos_eq]; rfl
          · unfold ttlNow; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h4)
      | HopLimit hl =>
        cases hl with
        | Default =>
          exact hdispatch_rfc (.setTtl 64) trivial (by simp) rfl (fun tr h1 h2 h3 _ => by
            refine ⟨?_, ?_, ?_, ?_⟩
            · unfold nagleOn; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
            · unfold reportsOn; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h2
            · unfold diffservNow; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h3
            · unfold ttlNow; rw [lastCall_snoc_some tr _ (.setTtl 64) _ (64 : Nat) rfl, hwf1.hop_limit_eq]; rfl)
        | Set v =>
          by_cases hv : v = 0#u8
          · exact hdispatch_local (by simp [tcpSettingAsk, hv])
              hwf1.nagle_eq hwf1.reports_en_eq hwf1.tos_eq (by simpa [hv] using hwf1.hop_limit_eq)
          · have hv0 : v.val ≠ 0 := fun h0 => hv (UScalar.eq_of_val_eq h0)
            exact hdispatch_rfc (.setTtl v.val) trivial (by simp) (by simp [tcpSettingAsk, hv0, UserCall.toAsk])
              (fun tr h1 h2 h3 _ => by
                refine ⟨?_, ?_, ?_, ?_⟩
                · unfold nagleOn; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
                · unfold reportsOn; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h2
                · unfold diffservNow; rw [lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h3
                · unfold ttlNow; rw [lastCall_snoc_some _ _ _ _ v.val rfl, hwf1.hop_limit_eq]; simp [hv])
      | R1Ms _ | Timestamps _ | Ecn _ | AckDelayMs _ | Cubic _ | ChallengeAckLimit _ =>
        exact hdispatch_local rfl hwf1.nagle_eq hwf1.reports_en_eq hwf1.tos_eq hwf1.hop_limit_eq

end TcpLayerTopHandshakeStatusSet
