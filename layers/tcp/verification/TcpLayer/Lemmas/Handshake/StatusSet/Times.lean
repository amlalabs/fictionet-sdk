import TcpLayer.Lemmas.Handshake.RowSpecs
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.User
import TcpLayer.Lemmas.Handshake.UserTrace
import TcpLayer.Lemmas.Handshake.Host.Log
import RfcFormTcpUniq
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.User.Helpers
/-! # TcpLayerTopHandshakeStatusSet: ACK deadlines, latest times and entry times over appended calls -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeHostLog
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeStatusSet
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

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
  exact Nat.max_eq_right (Nat.le_max_right (callTime now) (r.latest l))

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

theorem mem_proj_time {M : Type} : ∀ (tr : List (Entry M)) (ev : Event),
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
        cases e with
        | user t c => cases c <;> simp [Entry.event?] at he; subst he; rfl
        | wire w => simp [Entry.event?] at he; subst he; rfl
        | sent x _ => simp [Entry.event?] at he; subst he; rfl
        | received r _ => simp [Entry.event?] at he; subst he; rfl
        | _ => simp [Entry.event?] at he
      · obtain ⟨e', he', ht⟩ := mem_proj_time rest ev hr
        exact ⟨e', List.mem_cons_of_mem _ he', ht⟩

theorem mem_rxs_event {p : List Event} {r : Rx} (hr : r ∈ rxs p) :
    Event.received r ∈ p := by
  unfold rxs at hr
  obtain ⟨ev, hev, hfev⟩ := List.mem_filterMap.mp hr
  cases ev <;> simp [Event.rx?] at hfev
  subst hfev; exact hev

theorem lastKeepAliveTime_mem {a : Agreed} {p : List Event} {t0 : Nat}
    (h : lastKeepAliveTime a p = some t0) :
    ∃ x : Tx, Event.sent x ∈ p ∧ x.t = t0 := by
  have hgen : ∀ (xs : List (List Event × Event)) (acc : Option Nat),
      (xs.foldl (fun t pe => match pe.2 with
        | .sent x => if keepAliveForm (sndState a pe.1) x.seg then some x.t else t
        | .received r => if r.d.action == .process then none else t
        | _ => t) acc) = some t0 →
      (∃ t1, acc = some t1 ∧ t1 = t0) ∨ ∃ (pre : List Event) (x : Tx), (pre, Event.sent x) ∈ xs ∧ x.t = t0 := by
    intro xs
    induction xs with
    | nil => intro acc hf; exact Or.inl ⟨t0, hf, rfl⟩
    | cons hd tl ih =>
      intro acc hf
      simp only [List.foldl_cons] at hf
      let acc1 := match hd.2 with
        | .sent x => if keepAliveForm (sndState a hd.1) x.seg then some x.t else acc
        | .received r => if r.d.action == RxAction.process then none else acc
        | _ => acc
      rcases ih acc1 (by simpa [acc1] using hf) with ⟨t1, hacc1, rfl⟩ | ⟨pre, x, hmem, hxt⟩
      · cases hhd : hd.2 with
        | sent x =>
          simp only [acc1, hhd] at hacc1
          split at hacc1
          · exact Or.inr ⟨hd.1, x, by rw [← hhd]; exact List.mem_cons_self, Option.some.inj hacc1⟩
          · exact Or.inl ⟨t1, hacc1, rfl⟩
        | received r =>
          simp only [acc1, hhd] at hacc1
          split at hacc1
          · cases hacc1
          · exact Or.inl ⟨t1, hacc1, rfl⟩
        | _ =>
          simp only [acc1, hhd] at hacc1
          exact Or.inl ⟨t1, hacc1, rfl⟩
      · exact Or.inr ⟨pre, x, List.mem_cons_of_mem _ hmem, hxt⟩
  have hwp_mem : ∀ (l acc : List Event) (pre : List Event) (e : Event),
      (pre, e) ∈ withPrefixAux acc l → e ∈ l := by
    intro l
    induction l with
    | nil => intro acc pre e hm; simp [withPrefixAux] at hm
    | cons x rest ih =>
      intro acc pre e hm
      simp only [withPrefixAux, List.mem_cons] at hm
      rcases hm with heq | hr
      · obtain ⟨_, rfl⟩ := Prod.mk.inj heq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ _ hr)
  unfold lastKeepAliveTime at h
  rcases hgen (withPrefix p) none h with ⟨_, hc, _⟩ | ⟨pre, x, hmem, hxt⟩
  · cases hc
  · exact ⟨x, hwp_mem p [] pre (.sent x) hmem, hxt⟩

theorem mem_inc_entries_time_le {Secret M : Type}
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
              unfold listenCarried at hy
              rcases List.mem_append.mp hy with h1 | h2
              · exact ha_all y (List.mem_of_mem_take h1) tb htb
              · exact ha_all y (List.mem_of_mem_drop (List.mem_of_mem_filter h2)) tb htb
            | resumed =>
              rw [hst] at hfol; obtain ⟨b, hbeq, hdrop, -⟩ := hfol
              intro y hy tb htb
              rw [hdrop, resumeCarried] at hy
              rcases List.mem_append.mp hy with hy | hy
              · exact hbef b hbeq y (List.mem_of_mem_dropLast hy) tb htb
              · exact ha_all y (List.mem_append_right _ (List.mem_of_mem_filter hy)) tb htb
            | reopened =>
              rw [hst] at hfol
              obtain ⟨x0, y0, m0, -, _, hd_eq⟩ := hfol
              intro y hy tb htb
              rw [hd_eq, reopenCarried, List.mem_append] at hy
              rcases hy with hy | hy
              · exact ha_all y (List.mem_of_mem_filter hy) tb htb
              rw [List.mem_singleton] at hy
              subst hy
              obtain ⟨net, hnet, -, -⟩ := hok a List.mem_cons_self
              have hre := hreop.1 hst net hnet
              obtain ⟨x1, y1, tail, hx1_last, -, hd_proto, hy1_t, -, -⟩ := hre.2.2.1
              have hy0_eq : y1 = y0 := by
                have hdp : d.proto = .received y0 :: proj (entries d.own) := by
                  show proj (entries (d.carried ++ d.own)) = _
                  rw [hd_eq, Uniq.entries_append, Uniq.proj_append, reopenCarried_proj]
                  rfl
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

open TcpLayerTopTimersTickRow (refresh_cold_mask_spec)

#print axioms mem_proj_time

#print axioms mem_rxs_event

#print axioms lastKeepAliveTime_mem

end TcpLayerTopHandshakeStatusSet
