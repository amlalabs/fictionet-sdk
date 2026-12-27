import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Close.Spec.HostCloseSpec
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.RtoMs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseUserRfc
open TcpLayerTopHandshakeReclaim

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseHelpers

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

private theorem prefixesAux_mem_of_getElem? {α : Type} (acc xs : List α) (k : Nat) (x : α)
    (hk : xs[k]? = some x) :
    (acc ++ xs.take k, x) ∈ prefixesAux acc xs := by
  induction xs generalizing acc k with
  | nil => simp at hk
  | cons a rest ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp [prefixesAux]
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hk
      simp only [prefixesAux, List.mem_cons, List.take_succ_cons]
      right
      have h := ih (acc ++ [a]) k' hk
      simpa [List.append_assoc] using h

private theorem mem_prefixes_of_getElem? {α : Type} {xs : List α} {k : Nat} {x : α}
    (hk : xs[k]? = some x) : (xs.take k, x) ∈ prefixes xs :=
  prefixesAux_mem_of_getElem? [] xs k x hk

section other_slots

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A row observes its own host events and its record name. Host events for
other slots can move without changing this observation. -/
theorem rmi_of_subLog {l l' : List (CallsEv Msg)} {n : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (named : n ∈ names (toHostLog l'))
    (same : subLog n (toHostLog l') = subLog n (toHostLog l))
    (before : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l n row inc) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' n row inc :=
  { before with
    in_names := named
    listen_sync := fun state => by
      rw [awaitsAt_eq_of_subLog same, same]
      exact before.listen_sync state
    passive_binding_sync := by rw [awaitsAt_eq_of_subLog same]; exact before.passive_binding_sync
    syn_recv_listen_carried := by
      rw [awaitsAt_eq_of_subLog same]
      exact before.syn_recv_listen_carried }

theorem rmi_other_slot {l l' : List (CallsEv Msg)} {nm n : Nat}
    {r : conn.Conn Bf Rn} {inc : Inc Msg} {xs : List (Tagged Msg)}
    (hne : n ≠ nm) (hhost : toHostLog l' = toHostLog l ++ xs.map (HostEv.conn nm))
    (h : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l n r inc) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' n r inc :=
  rmi_of_subLog (by
    rw [hhost, TcpLayerTopRecoverable.names_append]
    exact List.mem_append_left _ h.in_names)
    (by rw [hhost, subLog_append_ne n nm (toHostLog l) xs hne]) h

theorem rmi_other_slot_back {l l' : List (CallsEv Msg)} {nm n : Nat}
    {r : conn.Conn Bf Rn} {inc : Inc Msg} {xs : List (Tagged Msg)}
    (hne : n ≠ nm) (hhost : toHostLog l' = toHostLog l ++ xs.map (HostEv.conn nm))
    (h : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' n r inc) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l n r inc :=
  rmi_of_subLog (by
      have h0 := h.in_names
      rw [hhost, TcpLayerTopRecoverable.names_append] at h0
      rcases List.mem_append.mp h0 with h1 | h1
      · exact h1
      · exfalso
        have hmem : ∀ ys : List (Tagged Msg), n ∈ names (ys.map (HostEv.conn nm)) → n = nm := by
          intro ys
          induction ys with
          | nil => intro hm; simp [names] at hm
          | cons y rest ih =>
            intro hm
            simp only [List.map_cons, names, List.filterMap_cons, List.mem_cons] at hm
            rcases hm with rfl | hr
            · rfl
            · exact ih hr
        exact hne (hmem xs h1))
    (by rw [hhost, subLog_append_ne n nm (toHostLog l) xs hne]) h

theorem slotWf_other_slot {cs cs' : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {i j : Usize} {r : conn.Conn Bf Rn}
    {nm : Nat} {xs : List (Tagged Msg)}
    (hji : j ≠ i) (hnm_eq : ∀ g, tcpNameId { row := i, generation := g } = nm → slotRecordId j r ≠ nm)
    (hcs_ne : ∀ n, n ≠ nm → cs' n = cs n)
    (hhost : toHostLog l' = toHostLog l ++ xs.map (HostEv.conn nm))
    (hn_ne : slotRecordId j r ≠ nm)
    (h : SlotWf laws config deviceMtu cs l j r) :
    SlotWf laws config deviceMtu cs' l' j r := by
  have _ := hji; have _ := hnm_eq
  have a15 := h.listener
  have a16 := h.connected
  refine { h with
      listener := ?_
      connected := ?_ }
  · intro hst
    obtain ⟨w, inc, hlast, hrmi, hgen⟩ := a15 hst
    exact ⟨w, inc, by rw [hcs_ne _ hn_ne]; exact hlast, rmi_other_slot hn_ne hhost hrmi, hgen⟩
  · intro hft
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
      b19, b20, b20b, b21, b22, b23, b24, b25, b26, b27, b28, inc, hlast, hrmi, hgen⟩ := a16 hft
    exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
      b19, b20, b20b, b21, b22, b23, b24, b25, b26, b27, b28, inc,
      by rw [hcs_ne _ hn_ne]; exact hlast, rmi_other_slot hn_ne hhost hrmi, hgen⟩

end other_slots

theorem entries_time_le_of_host {Secret M : Type} {L : List (HostEv M)}
    {cs : Nat → List (Inc M)} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (hnm : nm ∈ names L)
    {c : Inc M} (hc : c ∈ cs nm) {t : Nat}
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t) :
    ∀ x ∈ entries c.log, x.time ≤ t := by
  have hrec := hR.1 nm hnm
  obtain ⟨hfirst, hlink, -, hreop, -, hflat, -, -, hok0⟩ := hrec
  have hall_own : ∀ b ∈ cs nm, ∀ ev ∈ b.own, ∀ ta, ev.time = some ta → ta ≤ t := by
    intro b hb ev hev ta hta
    have hmem_flat : ev ∈ ((cs nm).map fun d => d.own).flatten :=
      List.mem_flatten.mpr ⟨b.own, List.mem_map.mpr ⟨b, hb, rfl⟩, hev⟩
    rw [← hflat] at hmem_flat
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem_flat
    exact ht (.conn nm x) (TcpLayerTopRecoverable.mem_subLog hx) ta (by simpa [HostEv.time, hxe] using hta)
  have hwalk : ∀ (before : Option (Conn M)) (xs : List (Inc M)) (j : Nat) (x y : Inc M),
      Linked before (xs.map Inc.toConn) → xs[j]? = some x → xs[j + 1]? = some y →
      ∃ bf, Follows bf x.toConn y.toConn ∧ (j = 0 → bf = before) ∧
        (∀ k, j = k + 1 → ∃ z, xs[k]? = some z ∧ bf = some z.toConn) := by
    intro before xs
    induction xs generalizing before with
    | nil => intro j _ _ _ h; simp at h
    | cons a rest ihx =>
      intro j x y hl hx hy
      cases rest with
      | nil => cases j <;> simp at hy
      | cons d ds =>
        simp only [List.map_cons, Linked] at hl
        cases j with
        | zero => simp at hx hy; subst hx hy; exact ⟨before, hl.1, (fun _ => rfl), (fun _ h => by cases h)⟩
        | succ j' =>
          simp only [List.getElem?_cons_succ] at hx hy
          obtain ⟨bf, h1, h2, h3⟩ := ihx (some a.toConn) j' x y hl.2 hx hy
          refine ⟨bf, h1, (fun h => by cases h), fun k hk => ?_⟩
          cases hk; cases j' with
          | zero => exact ⟨a, rfl, h2 rfl⟩
          | succ k' => exact h3 k' rfl
  have hwalkR : ∀ (xs : List (Inc M)) (j : Nat) (x y : Inc M),
      IncReopens cfgOf secret tolPpm xs → xs[j]? = some x → xs[j + 1]? = some y →
      y.start = .reopened → ∀ net, network x.pair = some net →
        ReopenOkUntimed cfgOf secret net tolPpm x.agreed x.proto y.agreed y.proto
          (proj (entries (resumedOwn ((xs.drop (j + 2)).map Inc.toConn)))) := by
    intro xs
    induction xs with
    | nil => intro j _ _ _ h; simp at h
    | cons a rest ihr =>
      intro j x y hr hx hy
      cases rest with
      | nil => cases j <;> simp at hy
      | cons d ds =>
        simp only [IncReopens] at hr
        cases j with
        | zero => simp at hx hy; subst hx hy; exact hr.1
        | succ j' => exact ihr j' x y hr.2 hx hy
  have hall_log : ∀ (idx : Nat) (b : Inc M), (cs nm)[idx]? = some b →
      ∀ ev ∈ b.log, ∀ ta, ev.time = some ta → ta ≤ t := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | h idx ih =>
      intro b hbi ev hev ta hta
      have hb_mem : b ∈ cs nm := List.mem_of_getElem? hbi
      rw [show b.log = b.carried ++ b.own from rfl, List.mem_append] at hev
      rcases hev with hcar | hown
      · cases idx with
        | zero =>
          obtain ⟨c0, rest0, hcs0, -, hc0_car⟩ := hfirst
          rw [hcs0] at hbi; cases hbi; rw [hc0_car] at hcar; cases hcar
        | succ m =>
          have hm_lt : m < (cs nm).length := by have := (List.getElem?_eq_some_iff.mp hbi).1; omega
          obtain ⟨p, hpm⟩ : ∃ p, (cs nm)[m]? = some p := ⟨(cs nm)[m]'hm_lt, List.getElem?_eq_getElem hm_lt⟩
          obtain ⟨_, ⟨_, _, hcm⟩, _, _⟩ := hwalk none (cs nm) m p b hlink hpm hbi
          cases hst : b.start with
          | fresh => simp only [hst] at hcm; rw [hcm] at hcar; cases hcar
          | listen =>
            simp only [hst] at hcm; rw [hcm] at hcar
            exact ih m (by omega) p hpm ev (Uniq.mem_of_mem_listenCarried hcar) ta hta
          | reopened =>
            simp only [hst] at hcm
            obtain ⟨x, y, m0, hplast, _, hby⟩ := hcm
            rw [hby, reopenCarried, List.mem_append, List.mem_singleton] at hcar
            rcases hcar with setting | rfl
            · exact ih m (by omega) p hpm ev (List.mem_filter.mp setting).1 ta hta
            · obtain ⟨net_p, hnet_p, -, -⟩ := hok0 p (List.mem_of_getElem? hpm)
              have hro := hwalkR (cs nm) m p b hreop hpm hbi hst net_p hnet_p
              obtain ⟨x', y', _, hx'last, _, hopen_eq, hyt, -, -⟩ := hro.2.2.1
              have hy_eq : y = y' := by
                have hbp : b.proto = .received y :: proj (entries b.own) := by
                  show proj (entries (b.carried ++ b.own)) = _
                  rw [hby, HostCalls.Uniq.entries_append, HostCalls.Uniq.proj_append, reopenCarried_proj]
                  rfl
                rw [hbp] at hopen_eq
                exact Event.received.inj (List.cons.inj hopen_eq).1
              have hx_eq : x = x' := by
                have hpp : p.proto.getLast? = some (.received x) := by
                  obtain ⟨prep, hp_eq⟩ := List.getLast?_eq_some_iff.mp hplast
                  show (proj (entries p.log)).getLast? = _
                  have heapp : ∀ xs ys : List (Ev M), entries (xs ++ ys) = entries xs ++ entries ys := by
                    intro xs ys; induction xs with | nil => rfl | cons a r ih => cases a <;> simp [entries, ih]
                  rw [hp_eq, heapp, show ∀ xs ys : List (Entry M), proj (xs ++ ys) = proj xs ++ proj ys from
                    fun _ _ => by simp [proj, List.filterMap_append]]
                  simp [entries, proj, Entry.event?]
                rw [hpp] at hx'last
                exact Event.received.inj (Option.some.inj hx'last)
              have hta_eq : ta = y.t := by simpa [Ev.time, Entry.time] using hta.symm
              rw [hta_eq, hy_eq, hyt, ← hx_eq]
              exact ih m (by omega) p hpm (.entry (.received x m0)) (List.mem_of_getLast? hplast) x.t rfl
          | resumed _ => simp only [hst] at hcm
      · exact hall_own b hb_mem ev hown ta hta
  obtain ⟨idx, hci⟩ := List.mem_iff_getElem?.mp hc
  intro x hx
  suffices ∀ ys : List (Ev M), (∀ ev ∈ ys, ∀ ta, ev.time = some ta → ta ≤ t) →
      x ∈ entries ys → x.time ≤ t from this c.log (hall_log idx c hci) hx
  intro ys hys hmem
  induction ys with
  | nil => cases hmem
  | cons y rest ih =>
    cases y with
    | entry en =>
      simp only [entries, List.mem_cons] at hmem
      rcases hmem with rfl | hr
      · exact hys (.entry x) (List.mem_cons_self ..) x.time rfl
      · exact ih (fun ev hev => hys ev (List.mem_cons_of_mem _ hev)) hr
    | rebuilt en =>
      simp only [entries, List.mem_cons] at hmem
      rcases hmem with rfl | hr
      · exact hys (.rebuilt x) (List.mem_cons_self ..) x.time rfl
      · exact ih (fun ev hev => hys ev (List.mem_cons_of_mem _ hev)) hr
    | dropped _ _ _ => exact ih (fun ev hev => hys ev (List.mem_cons_of_mem _ hev)) hmem
    | reset t0 s0 er0 =>
      simp only [entries, List.mem_cons] at hmem
      rcases hmem with rfl | hr
      · exact hys (.reset t0 s0 er0) (List.mem_cons_self ..) t0 rfl
      · exact ih (fun ev hev => hys ev (List.mem_cons_of_mem _ hev)) hr

/-! ## `call_close` helpers: `queued = 0` in `Listen`, `upsertReport` for `.closing`, and `arm_idle` on `FinWait1` -/

/-- On any trace satisfying `UserCallsStateOk` that is currently in `LISTEN`
(`listening tr = true`), no `SEND` call could have been accepted, so
`sendStream tr = []` and `queued a tr = 0`. -/
theorem queued_zero_of_listen {M : Type} (a : Agreed) (tr : List (Entry M)) (reopened : Bool)
    (hucs : UserCallsStateOk a tr reopened)
    (hlis : listening tr = true) :
    queued a tr = 0 := by
  have hstream : sendStream tr = [] := by
    unfold sendStream
    suffices hno : ∀ e ∈ tr, ∀ t d u p, e ≠ Entry.user t (.send d u p) by
      have hfm_nil : ∀ xs : List (Entry M),
          (∀ e ∈ xs, ∀ t d u p, e ≠ Entry.user t (.send d u p)) →
          xs.filterMap (fun e => match e with | .user _ (.send d _ _) => some d | _ => none) = [] := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons e rest ih =>
          intro hno'
          cases e with
          | user t u =>
            cases u with
            | send d ug ps => exact absurd rfl (hno' _ (List.mem_cons_self ..) t d ug ps)
            | _ => simp only [List.filterMap_cons]; exact ih (fun x hx => hno' x (List.mem_cons_of_mem _ hx))
          | _ => simp only [List.filterMap_cons]; exact ih (fun x hx => hno' x (List.mem_cons_of_mem _ hx))
      have hfm : (tr.filterMap fun e => match e with
          | .user _ (.send d _ _) => some d
          | _ => none) = [] := hfm_nil tr hno
      show (tr.filterMap fun e => match e with
          | .user _ (.send d _ _) => some d
          | _ => none).flatten = []
      rw [hfm]; rfl
    intro e he t d u p hsend
    subst hsend
    obtain ⟨i, hi_at⟩ := List.mem_iff_getElem?.mp he
    have hpre_i : (tr.take i, Entry.user t (.send d u p)) ∈ prefixes tr :=
      mem_prefixes_of_getElem? hi_at
    obtain ⟨hlive_i, _, hnlis_i⟩ := hucs _ hpre_i
    -- Unpack `listening tr = true`
    have hlis' := hlis
    unfold listening at hlis'
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hlis'
    obtain ⟨⟨⟨hlc_tr, hne_tr⟩, hps_tr⟩, hos_tr⟩ := hlis'
    -- Prefix `tr.take k` inherits `ended = false`, `peerSyn = none`, `ourSyns = []`
    have hproj_sub : ∀ k, ∃ suf, proj tr = proj (tr.take k) ++ suf := fun k => by
      have hsplit : tr = tr.take k ++ tr.drop k := (List.take_append_drop k tr).symm
      have happ : proj (tr.take k ++ tr.drop k) = proj (tr.take k) ++ proj (tr.drop k) :=
        List.filterMap_append
      exact ⟨proj (tr.drop k), by rw [← happ, ← hsplit]⟩
    have hpre_facts : ∀ k, ended (proj (tr.take k)) = false ∧
        (peerSyn (proj (tr.take k))).isNone = true ∧
        (ourSyns (proj (tr.take k))).isEmpty = true := by
      intro k
      obtain ⟨suf, hsuf⟩ := hproj_sub k
      refine ⟨?_, ?_, ?_⟩
      · cases h0 : ended (proj (tr.take k)) with
        | false => rfl
        | true =>
          have : ended (proj tr) = true := by
            rw [hsuf]; unfold ended
            rw [withPrefix_append_local, List.any_append]
            have h0' : (withPrefix (proj (tr.take k))).any _ = true := h0
            rw [h0']; rfl
          rw [this] at hne_tr; cases hne_tr
      · cases h0 : (peerSyn (proj (tr.take k))).isNone with
        | true => rfl
        | false =>
          have hps_some : (peerSyn (proj (tr.take k))).isSome = true := by
            cases h1 : peerSyn (proj (tr.take k)) <;> simp [h1] at h0 ⊢
          obtain ⟨ps, hps_eq⟩ := Option.isSome_iff_exists.mp hps_some
          have hps_eq' : (rxs (proj (tr.take k))).find? (fun r => r.seg.isSyn && (r.d.action == .process)) = some ps := hps_eq
          have hmem : ps ∈ rxs (proj (tr.take k)) := List.mem_of_find?_eq_some hps_eq'
          have hpred : (ps.seg.isSyn && (ps.d.action == .process)) = true :=
            List.find?_some (p := fun r : Rx => r.seg.isSyn && (r.d.action == .process)) hps_eq'
          have hmem' : ps ∈ rxs (proj tr) := by
            rw [hsuf]; simp only [rxs, List.filterMap_append, List.mem_append]; exact Or.inl hmem
          have hne_none : (peerSyn (proj tr)).isNone = false := by
            unfold peerSyn
            cases hf : (rxs (proj tr)).find? (fun r => r.seg.isSyn && (r.d.action == .process)) with
            | some _ => rfl
            | none => exact absurd hpred (by have := List.find?_eq_none.mp hf ps hmem'; simp [this])
          rw [hne_none] at hps_tr; cases hps_tr
      · cases h0 : (ourSyns (proj (tr.take k))).isEmpty with
        | true => rfl
        | false =>
          obtain ⟨s0, hs0⟩ : ∃ s0, s0 ∈ ourSyns (proj (tr.take k)) := by
            cases h1 : ourSyns (proj (tr.take k)) with
            | nil => simp [h1] at h0
            | cons a rest => exact ⟨a, List.mem_cons_self ..⟩
          have hmem' : s0 ∈ ourSyns (proj tr) := by
            rw [hsuf]; unfold ourSyns
            simp only [txs, List.filterMap_append, List.map_append, List.filter_append, List.mem_append]
            exact Or.inl hs0
          have : (ourSyns (proj tr)).isEmpty = false := by
            cases h1 : ourSyns (proj tr) with
            | nil => rw [h1] at hmem'; cases hmem'
            | cons _ _ => rfl
          rw [this] at hos_tr; cases hos_tr
    -- At `i`, `phase = .start`, so `connectionLive` implies `(tr.take i).any openCall = true`
    obtain ⟨hne_i, hps_i, hos_i⟩ := hpre_facts i
    have hph_i : phase a (proj (tr.take i)) = .start := by
      unfold phase established
      have hps_s : (peerSyn (proj (tr.take i))).isSome = false := by
        cases h1 : peerSyn (proj (tr.take i)) <;> simp [h1] at hps_i ⊢
      simp [hps_s, hos_i]
    have hopen_i : (tr.take i).any Entry.openCall = true := by
      unfold connectionLive at hlive_i
      rw [hph_i, hne_i] at hlive_i
      exact List.any_eq_true.mpr (by simpa using hlive_i)
    -- Since `listening (tr.take i) = false`, `lastCall (tr.take i) openFn ≠ some true`
    set openFn : UserCall → Option Bool := fun c => match c with
      | .openPassive _ => some true | .openActive .. => some false | _ => none
    have hnlc_i : lastCall (tr.take i) openFn ≠ some true := by
      intro hlc_i
      have : listening (tr.take i) = true := by
        change (lastCall (tr.take i) openFn == some true &&
          !ended (proj (tr.take i)) && (peerSyn (proj (tr.take i))).isNone &&
          (ourSyns (proj (tr.take i))).isEmpty) = true
        rw [hlc_i, hne_i, hps_i, hos_i]; rfl
      rw [this] at hnlis_i; cases hnlis_i
    -- Since `lastCall tr openFn = some true` while `lastCall (tr.take i) openFn ≠ some true`,
    -- there must be some `.user t2 (.openPassive la)` in `tr.drop i`!
    have hex_op : ∃ j t2 la, i ≤ j ∧ tr[j]? = some (Entry.user t2 (.openPassive la)) := by
      by_contra hno_op
      have hdrop_no : ∀ e ∈ tr.drop i, match e with
          | .user _ (.openPassive _) => False | _ => True := by
        intro x hx
        obtain ⟨k, hk_at⟩ := List.mem_iff_getElem?.mp hx
        have htr_at : tr[i + k]? = some x := by rwa [List.getElem?_drop] at hk_at
        cases x with
        | user t2 u2 =>
          cases u2 with
          | openPassive la => exact hno_op ⟨i + k, t2, la, Nat.le_add_right i k, htr_at⟩
          | _ => trivial
        | _ => trivial
      have htr_eq : tr = tr.take i ++ tr.drop i := (List.take_append_drop i tr).symm
      have hlc_tr' : lastCall (tr.take i ++ tr.drop i) openFn = some true := by
        rw [← htr_eq]; exact hlc_tr
      unfold lastCall at hlc_tr'
      rw [List.reverse_append, List.filterMap_append] at hlc_tr'
      generalize hfm : List.filterMap (fun e => match e with | Entry.user _ c => openFn c | _ => none) (tr.drop i).reverse = l_drop at hlc_tr'
      cases l_drop with
      | nil =>
        rw [List.nil_append] at hlc_tr'
        exact hnlc_i hlc_tr'
      | cons b bs =>
        rw [List.cons_append, List.head?_cons] at hlc_tr'
        have hb : b = true := Option.some.inj hlc_tr'
        subst hb
        have hmem_t : true ∈ List.filterMap (fun e => match e with | Entry.user _ c => openFn c | _ => none) (tr.drop i).reverse := by
          rw [hfm]; exact List.mem_cons_self ..
        obtain ⟨x, hx_rev, hx_fn⟩ := List.mem_filterMap.mp hmem_t
        have hbad := hdrop_no x (List.mem_reverse.mp hx_rev)
        cases x with
        | user t2 u2 =>
          cases u2 <;> simp [openFn] at hx_fn hbad
        | _ => simp at hx_fn
    obtain ⟨j, t2, la, hij, hj_at⟩ := hex_op
    have hpre_j : (tr.take j, Entry.user t2 (.openPassive la)) ∈ prefixes tr :=
      mem_prefixes_of_getElem? hj_at
    have hnlive_j : ¬ connectionLive a (tr.take j) reopened = true := hucs _ hpre_j
    -- Contradiction: `tr.take i` is a prefix of `tr.take j`, so `connectionLive` is true at `j`!
    obtain ⟨hne_j, -, -⟩ := hpre_facts j
    have hopen_j : (tr.take j).any Entry.openCall = true := by
      have hti : tr.take i = (tr.take j).take i := by rw [List.take_take, Nat.min_eq_left hij]
      have hsplit : tr.take j = tr.take i ++ (tr.take j).drop i := by
        conv_lhs => rw [← List.take_append_drop i (tr.take j), ← hti]
      rw [hsplit, List.any_append, hopen_i]; rfl
    exact hnlive_j (by unfold connectionLive; rw [hopen_j, hne_j]; rfl)
  unfold queued written; rw [hstream]; simp

theorem arm_idle_finWait1_notBefore {Bf Rn : Type} {c : conn.Conn Bf Rn} {now1 : U64}
    (hidle : c.idle = conn.Idle.On)
    (hut_wf : c.user_timeout_ms = seq.FAR ∨
      (1 ≤ c.user_timeout_ms.val ∧ c.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hout_le : c.retrans.retry_since.val ≤ now1.val)
    (hlh_le : c.last_heard.val ≤ now1.val)
    (hiss_le : c.send.iss.val ≤ c.send.una.val)
    (hfut_ne : TcpLayerTopCloseSpec.finWait1UserTimeout c ≠ seq.FAR) :
    let c' : conn.Conn Bf Rn :=
      { c with
        now := now1,
        owes := true,
        changed := true,
        incarnation.state := conn.State.FinWait1,
        incarnation.send := { c.incarnation.send with fin := conn.Fin.Queued },
        incarnation.keep_alive_at := seq.FAR,
        incarnation.user_timeout_at := TcpLayerTopCloseSpec.finWait1UserTimeout c }
    IdleEligibleOrUserTimeoutActive c' ∧
    ∃ t_arm, t_arm ≤ now1.val ∧ t_arm < (TcpLayerTopCloseSpec.finWait1UserTimeout c).val := by
  intro c'
  have hfut_orig : c'.user_timeout_at ≠ seq.FAR := hfut_ne
  unfold TcpLayerTopCloseSpec.finWait1UserTimeout at hfut_ne ⊢
  by_cases hms : c.user_timeout_ms = seq.FAR
  · simp [hms] at hfut_ne
  · simp only [hms, ↓reduceIte] at hfut_ne ⊢
    have hms_pos : 1 ≤ c.user_timeout_ms.val := by
      rcases hut_wf with h | h
      · exact absurd h hms
      · exact h.1
    have hrest :
        ¬ (c.send.window = 0#u64 ∧ c.probe_answered = conn.Answered.Yes ∧
            c.send.una ≠ c.send.iss) →
        ((if TcpEffect.undelivered c then core.num.U64.saturating_add (TcpEffect.undeliveredSince c) c.user_timeout_ms
          else if (c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8) then
            TcpEffect.greater (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
              (core.num.U64.saturating_add c.keep_alive_from (TcpEffect.fullLimit (TcpEffect.rtoMs c)))
          else seq.FAR) ≠ seq.FAR) →
        IdleEligibleOrUserTimeoutActive c' ∧
        ∃ t_arm, t_arm ≤ now1.val ∧
          t_arm < (if TcpEffect.undelivered c then core.num.U64.saturating_add (TcpEffect.undeliveredSince c) c.user_timeout_ms
            else if (c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8) then
              TcpEffect.greater (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
                (core.num.U64.saturating_add c.keep_alive_from (TcpEffect.fullLimit (TcpEffect.rtoMs c)))
            else seq.FAR).val := by
      intro hnot_zw hne2
      by_cases hgt : TcpEffect.undelivered c = true
      · simp only [hgt, ↓reduceIte] at hne2 ⊢
        have hgt' : TcpEffect.undelivered c' = true := hgt
        have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
          rw [UScalar.max_def]; simp [UScalarTy.numBits]
        have hsat : (core.num.U64.saturating_add (TcpEffect.undeliveredSince c) c.user_timeout_ms).val =
            min 18446744073709551615 ((TcpEffect.undeliveredSince c).val + c.user_timeout_ms.val) := by
          rw [core.num.U64.saturating_add_val_eq, hmax]
        have hfar : seq.FAR.val = 18446744073709551615 := by
          simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
        have hlt_max : (core.num.U64.saturating_add (TcpEffect.undeliveredSince c) c.user_timeout_ms).val < 18446744073709551615 := by
          have hne_val : (core.num.U64.saturating_add (TcpEffect.undeliveredSince c) c.user_timeout_ms).val ≠ seq.FAR.val :=
            fun heq => hne2 (UScalar.eq_of_val_eq heq)
          omega
        refine ⟨⟨hidle, Or.inr ⟨hfut_orig, hms, trivial, hnot_zw, Or.inl hgt'⟩⟩,
          min c.retrans.retry_since.val c.retrans.probe_since.val, (Nat.min_le_left _ _).trans hout_le, ?_⟩
        have since := TcpEffect.le_undeliveredSince c
        change _ < (core.num.U64.saturating_add (TcpEffect.undeliveredSince c) c.user_timeout_ms).val
        change min c.retrans.retry_since.val c.retrans.probe_since.val ≤ _ at since
        omega
      · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at hne2 ⊢
        by_cases hka : ((c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8)) = true
        · simp only [hka, ↓reduceIte] at hne2 ⊢
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hka
          have hka1 : c.keep_alive_ms ≠ seq.FAR := hka.1
          have hka2 : 2 ≤ c.probes_unanswered.val := hka.2
          have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
            rw [UScalar.max_def]; simp [UScalarTy.numBits]
          have hsat : (core.num.U64.saturating_add c.last_heard c.user_timeout_ms).val =
              min 18446744073709551615 (c.last_heard.val + c.user_timeout_ms.val) := by
            rw [core.num.U64.saturating_add_val_eq, hmax]
          have hfar : seq.FAR.val = 18446744073709551615 := by
            simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
          have hge_left : (core.num.U64.saturating_add c.last_heard c.user_timeout_ms).val ≤
              (TcpEffect.greater (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
                (core.num.U64.saturating_add c.keep_alive_from (TcpEffect.fullLimit (TcpEffect.rtoMs c)))).val := by
            unfold TcpEffect.greater
            split_ifs with hcmp
            · have : (core.num.U64.saturating_add c.last_heard c.user_timeout_ms).val <
                (core.num.U64.saturating_add c.keep_alive_from (TcpEffect.fullLimit (TcpEffect.rtoMs c))).val := hcmp
              omega
            · exact Nat.le_refl _
          have hlt_max : (TcpEffect.greater (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
              (core.num.U64.saturating_add c.keep_alive_from (TcpEffect.fullLimit (TcpEffect.rtoMs c)))).val < 18446744073709551615 := by
            have hne_val : (TcpEffect.greater (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
                (core.num.U64.saturating_add c.keep_alive_from (TcpEffect.fullLimit (TcpEffect.rtoMs c)))).val ≠ seq.FAR.val :=
              fun heq => hne2 (UScalar.eq_of_val_eq heq)
            have hbd := (TcpEffect.greater (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
                (core.num.U64.saturating_add c.keep_alive_from (TcpEffect.fullLimit (TcpEffect.rtoMs c)))).hBounds
            change _ < 2 ^ 64 at hbd
            omega
          refine ⟨⟨hidle, Or.inr ⟨hfut_orig, hms, trivial, hnot_zw, Or.inr ⟨hka1, hka2⟩⟩⟩,
            c.last_heard.val, hlh_le, by omega⟩
        · simp only [hka, Bool.false_eq_true, ↓reduceIte] at hne2
          exact absurd rfl hne2
    cases hp : c.probe_answered with
    | No =>
      simp only [hp, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hfut_ne ⊢
      exact hrest (by rintro ⟨-, h2, -⟩; rw [hp] at h2; cases h2) hfut_ne
    | Yes =>
      by_cases hw0 : c.send.window = 0#u64
      · by_cases hgt_iss : c.send.una > c.send.iss
        · simp only [hp, hw0, hgt_iss, decide_true, Bool.and_true, ↓reduceIte] at hfut_ne
          exact absurd rfl hfut_ne
        · have heq_iss : c.send.una = c.send.iss := by
            apply UScalar.eq_of_val_eq
            have : ¬ (c.send.iss.val < c.send.una.val) := hgt_iss
            omega
          simp only [hp, hw0, hgt_iss, decide_true, decide_false, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte] at hfut_ne ⊢
          exact hrest (by rintro ⟨-, -, h3⟩; exact h3 heq_iss) hfut_ne
      · simp only [hp, hw0, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hfut_ne ⊢
        exact hrest (by rintro ⟨h1, -, -⟩; exact hw0 h1) hfut_ne

theorem finWait1UserTimeout_val_eq_userTimeoutDeadline {Bf Rn : Type}
    (c r' : conn.Conn Bf Rn)
    (hst : r'.state = conn.State.FinWait1)
    (h1 : r'.user_timeout_ms = c.user_timeout_ms)
    (h2 : r'.send.window = c.send.window)
    (h3 : r'.probe_answered = c.probe_answered)
    (h4 : r'.send.max = c.send.max)
    (h5 : r'.send.una = c.send.una)
    (h6 : r'.retrans.retry_since = c.retrans.retry_since)
    (probeSince : r'.retrans.probe_since = c.retrans.probe_since)
    (h7 : r'.keep_alive_ms = c.keep_alive_ms)
    (h8 : r'.probes_unanswered = c.probes_unanswered)
    (h9 : r'.last_heard = c.last_heard)
    (h10 : r'.keep_alive_from = c.keep_alive_from)
    (h11 : r'.rtt.rto = c.rtt.rto)
    (h12 : r'.send.iss = c.send.iss)
    (h13 : r'.retrans.first_handoff = c.retrans.first_handoff)
    (hiss_le : c.send.iss.val ≤ c.send.una.val) :
    (TcpLayerTopCloseSpec.finWait1UserTimeout c).val = userTimeoutDeadline r' := by
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hsat : ∀ a b : U64, (core.num.U64.saturating_add a b).val = min (a.val + b.val) seq.FAR.val := fun a b => by
    rw [core.num.U64.saturating_add_val_eq, hmax, hfar]; omega
  have hmax64 : ∀ a b : U64, (TcpEffect.greater a b).val = max a.val b.val := fun a b => by
    unfold TcpEffect.greater
    by_cases h : a < b
    · have hv : a.val < b.val := h; simp only [h, ↓reduceIte]; omega
    · have hv : ¬ (a.val < b.val) := h; simp only [h, ↓reduceIte]; omega
  have hund : TcpEffect.undelivered r' = TcpEffect.undelivered c := by
    unfold TcpEffect.undelivered
    rw [show r'.incarnation.send.max = c.incarnation.send.max from h4,
      show r'.incarnation.send.una = c.incarnation.send.una from h5,
      show r'.incarnation.retrans.first_handoff = c.incarnation.retrans.first_handoff from h13]
  have since : TcpEffect.undeliveredSince r' = TcpEffect.undeliveredSince c := by
    unfold TcpEffect.undeliveredSince
    rw [show r'.incarnation.send.window = c.incarnation.send.window from h2,
      show r'.incarnation.send.una = c.incarnation.send.una from h5,
      show r'.incarnation.send.iss = c.incarnation.send.iss from h12,
      show r'.incarnation.retrans.retry_since = c.incarnation.retrans.retry_since from h6,
      show r'.incarnation.retrans.probe_since = c.incarnation.retrans.probe_since from probeSince]
  unfold TcpLayerTopCloseSpec.finWait1UserTimeout userTimeoutDeadline
  rw [hst, h1, h2, h3, h5, h6, h7, h8, h9, h10, h11, h12, hund, since]
  by_cases hms : c.user_timeout_ms = seq.FAR
  · simp [hms]
  · have hho_f : TcpEffect.halfOpenPassive r' = false := by
      simp [TcpEffect.halfOpenPassive, TcpEffect.inSynReceived, show r'.incarnation.state = .FinWait1 from hst]
    simp only [hms, hho_f, ↓reduceIte, Bool.false_eq_true, or_false]
    have hbranch :
        (if TcpEffect.undelivered c then core.num.U64.saturating_add (TcpEffect.undeliveredSince c) c.user_timeout_ms
         else if (c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8) then
           TcpEffect.greater (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
             (core.num.U64.saturating_add c.keep_alive_from (TcpEffect.fullLimit (TcpEffect.rtoMs c)))
         else seq.FAR).val =
        if TcpEffect.undelivered c = true then
          min ((TcpEffect.undeliveredSince c).val + c.user_timeout_ms.val) seq.FAR.val
        else if c.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.probes_unanswered.val then
          max (min (c.last_heard.val + c.user_timeout_ms.val) seq.FAR.val)
            (min (c.keep_alive_from.val + TcpEffect.fullMs (min c.rtt.rto.val seq.FAR.val)) seq.FAR.val)
        else seq.FAR.val := by
      by_cases hgt : TcpEffect.undelivered c = true
      · simp only [hgt, ↓reduceIte, hsat]
      · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
        by_cases hka : c.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.probes_unanswered.val
        · have hkab : ((c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8)) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
            exact ⟨hka.1, hka.2⟩
          simp only [hkab, ↓reduceIte]
          split_ifs
          rw [hmax64, hsat, hsat, TcpEffect.min_add_fullLimit, TcpEffect.rtoMs_val]
        · have hkab : ((c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8)) = false := by
            cases hb : ((c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8))
            · rfl
            · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hb
              exact absurd ⟨hb.1, hb.2⟩ hka
          simp only [hkab, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          rfl
    cases hp : c.probe_answered with
    | Yes =>
      by_cases hw : c.send.window = 0#u64
      · by_cases hgt_iss : c.send.una > c.send.iss
        · have hne_iss : c.send.una.val ≠ c.send.iss.val := by
            have : c.send.iss.val < c.send.una.val := hgt_iss; omega
          simp [hw, hgt_iss, hne_iss]
        · have heq_iss : c.send.una.val = c.send.iss.val := by
            have : ¬ (c.send.iss.val < c.send.una.val) := hgt_iss; omega
          have heq_u : c.send.una = c.send.iss := UScalar.eq_of_val_eq heq_iss
          simp only [hw, hgt_iss, decide_true, decide_false, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          rw [show (c.send.una == c.send.iss) = true by rw [heq_u]; exact beq_self_eq_true _]
          simp only [Bool.true_eq_false, and_false, ↓reduceIte]
          exact hbranch
      · simp only [hw, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, false_and]
        exact hbranch
    | No =>
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, and_false, false_and]
      exact hbranch

end TcpLayerTopCloseHelpers
