import LinkLayer.Inv.State.NewTick.Construction
import LinkLayer.Effect.PopOwed
import LinkLayer.Effect.WriteRequest
import LinkLayer.Top.Form.OnlyTime

open Aeneas Aeneas.Std Result fictionet_layer_link
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerState

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Advancing `s.now` to `now'` (`s.now ≤ now'`) preserves `StateInv` via `State.at`. -/
theorem StateInv.tick {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (now' : U64) (hle : s.now.val ≤ now'.val) :
    StateInv c { s with now := now' } (q.at now'.val) := by
  refine
    (LinkStateFrame.inv_frame inv [.now] [.arpClock]
      (by frame_same)
      (by frame_same)
      (by
        state_frame_rest
        case clockEq =>
          exact rfl
        case deferredLe =>
          exact fun t ht => Nat.le_trans (inv.deferred_le t ht) hle
        case lastDeferralLe =>
          exact fun u hu => Nat.le_trans (inv.last_deferral_le u hu) hle
        case deferralsRel =>
          exact fun t ht => inv.deferrals_rel t (by simp only at ht; omega)
        case deferredNowFresh =>
          exact deferredNowFresh_of_tick inv now' hle
        case nbUnfailed =>
          exact fun row member used expiry found => (inv.nb_unfailed row member used expiry found).trans hle
        case nbResolvedInTable =>
          exact fun n hn hr hlt =>
              inv.nb_resolved_in_table n hn hr (Nat.lt_of_le_of_lt hle hlt)
        case tablePro =>
          exact fun ea hea =>
              let ⟨h1, h2, h3, h4⟩ := inv.table_pro ea hea
              ⟨h1, h2, h3, Nat.le_trans h4 hle⟩
        case askedBound =>
          exact fun p hp => by
              rcases inv.asked_bound p hp with h | h
              · exact Or.inl h
              · exact Or.inr (Nat.le_trans h hle)
        case nbAskedLe =>
          exact fun n hn a ha => Nat.le_trans (inv.nb_asked_le n hn a ha) hle
        case nbHoldEnds =>
          exact fun row member => (inv.nb_hold_ends row member).imp_left fun ends =>
            ends.trans (Nat.add_le_add_right hle _)
        case nbArpWaiting =>
          exact fun row member unresolved counted entry found same =>
            (inv.nb_arp_waiting row member unresolved counted entry found same).trans hle
        case nbArpCooldown =>
          exact fun address expiry active => inv.nb_arp_cooldown address expiry (Nat.lt_of_le_of_lt hle active)
        case owedNdRel =>
          obtain ⟨dropped, live, heq, hdrop, hlive⟩ := inv.owed_nd_rel
          refine ⟨dropped, live, heq, fun x hx => ?_, hlive.imp fun {out sol} h => ?_⟩
          · rcases hdrop x hx with ⟨h1, hmd | ⟨h2, h3⟩⟩
            · exact ⟨h1, Or.inl hmd⟩
            · exact ⟨h1, Or.inr ⟨h2, Nat.lt_of_lt_of_le h3.1 hle,
                fun t ht => h3.2 t (by simp only at ht; omega)⟩⟩
          · refine { h with received_le := Nat.le_trans h.received_le ?_ }
            change q.arp.clock ≤ now'.val
            rw [inv.clock_eq]; exact hle
        case ownDadInv =>
          exact fun i hi o ho ht =>
              have o_dad := inv.own_dad_inv i hi o ho ht
              { o_dad with
                started_le := Nat.le_trans o_dad.started_le hle
                sent_once := fun h =>
                  let ⟨a, b, c⟩ := o_dad.sent_once h; ⟨a, Nat.le_trans b hle, c⟩ }
        case ownRefusedInv =>
          exact fun i hi o ho ht => by
              obtain ⟨h1, h2⟩ := inv.own_refused_inv i hi o ho ht
              exact ⟨h1, fun t ht => let ⟨a, b, c⟩ := h2 t ht; ⟨a, b, Nat.le_trans c hle⟩⟩
        case cacheFields =>
          exact fun n hn hnz =>
              have n_cf := inv.cache_fields n hn hnz
              { n_cf with
                since_owed := fun live => (n_cf.since_owed live).imp_right (Nat.le_trans · hle)
                since_le := Nat.le_trans n_cf.since_le hle
                spaced_le := fun t ht => Nat.le_trans (n_cf.spaced_le t ht) hle }
        case ndCooldown =>
          exact inv.nd_cooldown.later hle
        case nsUnheldLe =>
          exact inv.ns_unheld_le.mono hle
        case retransChangedAtLe =>
          exact Nat.le_trans inv.retransChangedAt_le hle
        case routersFields =>
          exact fun r hr hnz =>
              let ⟨h1, h2⟩ := inv.routers_fields r hr hnz
              ⟨Nat.le_trans h1 hle, h2⟩
        case enabledInv =>
          exact ⟨inv.enabled_inv.1, fun he =>
              let ⟨h1, h2, h3⟩ := inv.enabled_inv.2 he
              ⟨Nat.le_trans h1 hle, h2, h3⟩⟩
        case rsLen =>
          exact ⟨inv.rs_len.1, inv.rs_len.2.1, fun a ha => Nat.le_trans (inv.rs_len.2.2 a ha) hle⟩
        case rsLast =>
          exact ⟨fun h a ha late =>
              let ⟨m, h1, h2, h3⟩ := inv.rs_last.1 h a ha late
              ⟨m, h1, h2, Nat.le_trans h3 hle⟩, fun h =>
              let ⟨l, h1, h2, h3⟩ := inv.rs_last.2 h
              ⟨l, h1, Nat.le_trans h2 hle, h3⟩⟩))

/-- Updating `q.nd.missedDeadline` monotonically preserves `StateInv`. -/
theorem StateInv.with_missedDeadline {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (m : Bool)
    (hmono : q.nd.missedDeadline = true → m = true) :
    StateInv c s { q with nd := { q.nd with missedDeadline := m } } :=
  (LinkStateFrame.inv_frame inv [] [.ndMissedDeadline]
    (by frame_same)
    (by frame_same)
    (by
      state_frame_rest
      case owedNdRel =>
        obtain ⟨dropped, live, heq, hdrop, hlive⟩ := inv.owed_nd_rel
        refine ⟨dropped, live, heq, fun x hx => ?_,
          hlive.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h⟩
        exact (hdrop x hx).imp_right (.imp_left hmono)))

/-- Erasing one expired ARP table entry preserves `StateInv`. -/
theorem StateInv.flush_one {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (e : _root_.Link.Arp.Entry) (a : _root_.Link.Arp.Times)
    (hmem : (e, a) ∈ q.arp.table) (hexp : a.merged + c.station.timeout ≤ q.arp.clock) :
    ∃ m,
      _root_.Link.Calls.Step c q (.station (.flush q.arp.clock e a))
        { q with arp := { q.arp with table := q.arp.table.erase (e, a) },
                 nd := { q.nd with missedDeadline := m } } ∧
      StateInv c s
        { q with arp := { q.arp with table := q.arp.table.erase (e, a) },
                 nd := { q.nd with missedDeadline := m } } := by
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd q.arp.clock
  have hstep : _root_.Link.Calls.Step c q (.station (.flush q.arp.clock e a))
      { q with arp := { q.arp with table := q.arp.table.erase (e, a) },
               nd := { q.nd with missedDeadline := m } } := by
    refine LinkStep.station_iff.mpr ⟨{ q.arp with table := q.arp.table.erase (e, a) }, m,
      { station := ⟨le_refl _, hmem, hexp, rfl⟩, missed := hm, next := rfl,
        ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv.bareIp_false }⟩
  refine ⟨m, hstep, ?_⟩
  have hne_ea : ∀ ea : _root_.Link.Arp.Entry × _root_.Link.Arp.Times,
      q.arp.clock < ea.2.merged + c.station.timeout → ea ≠ (e, a) := by
    intro ea hlt heq; subst heq; exact Nat.not_lt.mpr hexp hlt
  have hmem_erase : ∀ ea : _root_.Link.Arp.Entry × _root_.Link.Arp.Times,
      q.arp.clock < ea.2.merged + c.station.timeout →
      (ea ∈ q.arp.table.erase (e, a) ↔ ea ∈ q.arp.table) := by
    intro ea hlt
    exact List.mem_erase_of_ne (hne_ea ea hlt)
  refine (StateInv.with_missedDeadline (q := { q with arp := { q.arp with table := q.arp.table.erase (e, a) } }) ?_ m (fun h => hm.mpr (Or.inl h)))
  exact
    (LinkStateFrame.inv_frame inv [] [.arpTable]
      (by frame_same)
      (by frame_same)
      (by
        state_frame_rest
        case nbResolvedInTable =>
          exact fun n hn hr hlt => by
              obtain ⟨a', a'_held⟩ := inv.nb_resolved_in_table n hn hr hlt
              have ha' := a'_held.until_eq
              refine ⟨a', { a'_held with mem := (hmem_erase _ ?_).mpr a'_held.mem }⟩
              have hkeq : c.station.timeout = s.keep_ms.val := inv.station_timeout
              have hclk : q.arp.clock = s.now.val := inv.clock_eq
              dsimp only
              omega
        case tablePro =>
          exact fun ea hea => inv.table_pro ea (List.mem_of_mem_erase hea)
        case tableNodup =>
          have hsub : (q.arp.table.erase (e, a)).Sublist q.arp.table := List.erase_sublist
          exact (hsub.map (·.1.spa)).nodup inv.table_nodup
        case nbArpWaiting =>
          exact fun row member unresolved counted entry found =>
            inv.nb_arp_waiting row member unresolved counted entry (List.mem_of_mem_erase found)))

/-- Concatenating two runs. -/
theorem runs_nil_eq {Q E : Type} {step : Q → E → Q → Prop} {q q' : Q}
    (h : Machines.Rfc.Runs (fun x => x = q) step [] q') : q' = q := by
  generalize hl : ([] : List E) = l at h
  cases h with
  | nil h0 => exact h0
  | snoc _ _ =>
    have := congrArg List.length hl
    simp at this

/-- The first step of a run, and the run after it. -/
theorem runs_cons_split {Q E : Type} {step : Q → E → Q → Prop} {q q' : Q} {e : E} {es : List E}
    (h : Machines.Rfc.Runs (fun x => x = q) step (e :: es) q') :
    ∃ q₁, step q e q₁ ∧ Machines.Rfc.Runs (fun x => x = q₁) step es q' := by
  induction es using List.reverseRecOn generalizing q' with
  | nil =>
    generalize hl : [e] = l at h
    cases h with
    | nil _ => cases hl
    | snoc r s =>
      rename_i log q₀ e'
      have hlen := congrArg List.length hl
      simp at hlen
      subst hlen
      simp at hl
      subst hl
      have hq₀ : q₀ = q := runs_nil_eq r
      subst hq₀
      exact ⟨q', s, .nil rfl⟩
  | append_singleton xs x ih =>
    generalize hl : (e :: (xs ++ [x])) = l at h
    cases h with
    | nil _ => cases hl
    | snoc r s =>
      rename_i log q₀ e'
      have heq : (e :: xs) ++ [x] = log ++ [e'] := by simpa using hl
      have hlog := List.append_inj_left' heq rfl
      subst hlog
      have hx : x = e' := by
        have := List.append_inj_right' heq rfl
        simpa using this
      subst hx
      obtain ⟨q₁, hs1, hr1⟩ := ih r
      exact ⟨q₁, hs1, .snoc hr1 s⟩

theorem runs_append {S E : Type} {init : S → Prop} {step : S → E → S → Prop}
    {l₁ l₂ : List E} {q₁ q₂ : S}
    (h₁ : Machines.Rfc.Runs init step l₁ q₁)
    (h₂ : Machines.Rfc.Runs (fun x => x = q₁) step l₂ q₂) :
    Machines.Rfc.Runs init step (l₁ ++ l₂) q₂ := by
  induction h₂ with
  | nil h => subst h; simpa using h₁
  | snoc _ hstep ih =>
    rw [← List.append_assoc]
    exact .snoc ih hstep

/-- What `flush_expired_with_nd` gives about `es`, `q'`. -/
structure FlushExpiredWithNdPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es,
      LinkSilentStamped c q.arp.clock e)
  clock_eq : q'.arp.clock = q.arp.clock
  asked_eq : q'.arp.asked = q.arp.asked
  inv : StateInv c s q'
  table_sublist : q'.arp.table.Sublist q.arp.table
  fresh : (∀ ea ∈ q'.arp.table, q'.arp.clock < ea.2.merged + c.station.timeout)
  nd_kept : (q.nd.missedDeadline = false → ¬ q.nd.Overdue c q.arp.clock → q'.nd = q.nd)
  flushes : ∀ e ∈ es, ∃ entry after, e = .station (.flush q.arp.clock entry after)

/-- Flush all expired ARP table entries via a silent sequence of `.station (.flush ...)` events. -/
private theorem StateInv.flush_expired_nd_aux (n : Nat) {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (hlen : q.arp.table.length ≤ n) :
    ∃ es q', FlushExpiredWithNdPost c s q es q' := by
  induction n generalizing q with
  | zero =>
    have hemp : q.arp.table = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    exact ⟨[], q, { runs := .nil rfl, silent := by simp, clock_eq := rfl, asked_eq := rfl, inv := inv,
                    fresh := by simp [hemp], table_sublist := .refl _, nd_kept := fun _ _ => rfl, flushes := by simp }⟩
  | succ k ih =>
    by_cases hall : ∀ ea ∈ q.arp.table, q.arp.clock < ea.2.merged + c.station.timeout
    · exact ⟨[], q, { runs := .nil rfl, silent := by simp, clock_eq := rfl, asked_eq := rfl, inv := inv,
                      fresh := hall, table_sublist := .refl _, nd_kept := fun _ _ => rfl, flushes := by simp }⟩
    · have hex : ∃ ea ∈ q.arp.table, ea.2.merged + c.station.timeout ≤ q.arp.clock := by
        by_contra hno
        apply hall
        intro ea hea
        by_contra hle
        exact hno ⟨ea, hea, by omega⟩
      obtain ⟨⟨e, a⟩, hmem, hexp⟩ := hex
      obtain ⟨m, hstep, inv1⟩ := inv.flush_one e a hmem hexp
      have hlen1 : (q.arp.table.erase (e, a)).length ≤ k := by
        have hlt := List.length_erase_of_mem hmem
        omega
      obtain ⟨es, q', post⟩ := ih inv1 hlen1
      have hruns := post.runs
      have hsil := post.silent
      have quiet := post.nd_kept
      refine ⟨.station (.flush q.arp.clock e a) :: es, q', { runs := ?_, silent := ?_,
                                                             clock_eq := post.clock_eq, asked_eq := post.asked_eq, inv := post.inv, fresh := post.fresh, nd_kept := ?_,
                                                             table_sublist := post.table_sublist.trans List.erase_sublist,
                                                             flushes := List.forall_mem_cons.mpr ⟨⟨e, a, rfl⟩, post.flushes⟩ }⟩
      · have h0 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [] q :=
          .nil rfl
        have h1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
            [.station (.flush q.arp.clock e a)]
            { q with arp := { q.arp with table := q.arp.table.erase (e, a) },
                     nd := { q.nd with missedDeadline := m } } :=
          .snoc h0 hstep
        simpa using runs_append h1 hruns
      · intro ev hev
        rcases List.mem_cons.mp hev with rfl | hrest
        · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · exact hsil ev hrest
      · intro missed overdue
        replace hstep := LinkStep.station_iff.mp hstep
        obtain ⟨_, reported, hstep⟩ := hstep
        have recorded := hstep.missed
        have assembled := hstep.next
        have same : reported = m := (congrArg (fun state => state.nd.missedDeadline) assembled).symm
        have clear : m = false := by
          cases value : m with
          | false => rfl
          | true =>
            exfalso
            rw [← same] at value
            rcases recorded.mp value with prior | late
            · rw [missed] at prior
              cases prior
            · exact overdue late
        have unchanged : { q.nd with missedDeadline := m } = q.nd := by
          rw [clear, ← missed]
        have quiet' := quiet (by rw [unchanged]; exact missed) (by rw [unchanged]; exact overdue)
        rw [unchanged] at quiet'
        exact quiet'

/-- Clearing expired ARP entries preserves neighbor discovery when its deadlines are current. -/
theorem StateInv.flush_expired_with_nd {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∃ es q', FlushExpiredWithNdPost c s q es q' :=
  inv.flush_expired_nd_aux q.arp.table.length (le_refl _)

/-- What `flush_expired` gives about `es`, `q'`. -/
structure FlushExpiredPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es,
      LinkSilentStamped c q.arp.clock e)
  clock_eq : q'.arp.clock = q.arp.clock
  inv : StateInv c s q'
  table_sublist : q'.arp.table.Sublist q.arp.table
  fresh : (∀ ea ∈ q'.arp.table, q'.arp.clock < ea.2.merged + c.station.timeout)

theorem StateInv.flush_expired {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∃ es q', FlushExpiredPost c s q es q' :=
  by
    obtain ⟨es, final, post⟩ := inv.flush_expired_with_nd
    exact ⟨es, final, { runs := post.runs,
                        silent := post.silent,
                        clock_eq := post.clock_eq,
                        inv := post.inv,
                        table_sublist := post.table_sublist,
                        fresh := post.fresh }⟩

/-- What `forget_unkept` gives about `es`, `q'`. -/
structure ForgetUnkeptPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (x : U32) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun y => y = q) (_root_.Link.Calls.Step c) es q'
  quiet : (∀ e ∈ es,
      LinkSilentUntimed c e)
  clock_eq : q'.arp.clock = q.arp.clock
  asked_eq : q'.arp.asked = q.arp.asked
  table_sublist : q'.arp.table.Sublist q.arp.table
  addrs4_eq : q'.addrs4 = q.addrs4
  nd_eq : q'.nd = q.nd
  inv : StateInv c s q'
  fresh : (∀ ea ∈ q'.arp.table, q'.arp.clock < ea.2.merged + c.station.timeout)
  spa_ne : (∀ ea ∈ q'.arp.table, ea.1.spa ≠ bytes4 x)

/-- Erasing a recorded pair for an address absent from the native cache keeps the native relation. -/
theorem StateInv.forget_unkept_entry {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {e : _root_.Link.Arp.Entry} {a : _root_.Link.Arp.Times}
    (hmem : (e, a) ∈ q.arp.table)
    (hnot : ∀ n ∈ s.neighbours.val, n.kept = .Resolved → s.now.val < n.until.val → bytes4 n.address ≠ e.spa) :
    let q' := { q with arp := { q.arp with table := q.arp.table.erase (e, a) } }
    _root_.Link.Calls.Step c q (.station (.forget e a)) q' ∧ StateInv c s q' := by
  let q' : _root_.Link.Calls.State :=
    { q with arp := { q.arp with table := q.arp.table.erase (e, a) } }
  have hstep : _root_.Link.Calls.Step c q (.station (.forget e a)) q' :=
    LinkStep.station_iff.mpr ⟨{ q.arp with table := q.arp.table.erase (e, a) }, q.nd.missedDeadline, { station := ⟨hmem, rfl⟩, missed := rfl, next := rfl, ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv.bareIp_false }⟩
  have hmem_erase : ∀ ea, ea.1.spa ≠ e.spa →
      (ea ∈ q.arp.table.erase (e, a) ↔ ea ∈ q.arp.table) := by
    intro ea hne
    refine List.mem_erase_of_ne (fun h => hne ?_)
    rw [h]
  have hinv' : StateInv c s q' :=
    (LinkStateFrame.inv_frame inv [] [.arpTable]
      (by frame_same)
      (by frame_same)
      (by
        state_frame_rest
        case nbResolvedInTable =>
          exact fun n hn hr hlt => by
              obtain ⟨a', a'_held⟩ := inv.nb_resolved_in_table n hn hr hlt
              refine ⟨a', { a'_held with mem := (hmem_erase _ ?_).mpr a'_held.mem }⟩
              intro h
              exact hnot n hn hr hlt h
        case tablePro =>
          exact fun ea hea => inv.table_pro ea (List.mem_of_mem_erase hea)
        case tableNodup =>
          have hsub : (q.arp.table.erase (e, a)).Sublist q.arp.table := List.erase_sublist
          exact (hsub.map (·.1.spa)).nodup inv.table_nodup
        case nbArpWaiting =>
          exact fun row member unresolved counted entry found =>
            inv.nb_arp_waiting row member unresolved counted entry (List.mem_of_mem_erase found)))
  exact ⟨hstep, hinv'⟩

/-- Each request time that a reached native row remembers belongs to its address in the record. -/
def ArpRequestsRecorded (s : lm.State) (q : _root_.Link.Calls.State) : Prop :=
  ∀ row ∈ s.neighbours.val, ∀ at_ : U64, row.asked = .At at_ →
    (bytes4 row.address, at_.val) ∈ q.arp.asked

theorem ArpRequestsRecorded.same {s next : lm.State} {q : _root_.Link.Calls.State}
    (recorded : ArpRequestsRecorded s q) (rows : next.neighbours.val = s.neighbours.val) :
    ArpRequestsRecorded next q := by
  unfold ArpRequestsRecorded
  rw [rows]
  exact recorded

theorem ArpRequestsRecorded.write {s next : lm.State} {q : _root_.Link.Calls.State} {i : Nat} {row : Neighbour}
    (recorded : ArpRequestsRecorded s q) (rows : next.neighbours.val = s.neighbours.val.set i row)
    (pair : ∀ at_ : U64, row.asked = .At at_ → (bytes4 row.address, at_.val) ∈ q.arp.asked) :
    ArpRequestsRecorded next q := by
  intro n member at_ asked
  rw [rows] at member
  rcases List.mem_or_eq_of_mem_set member with old | rfl
  · exact recorded n old at_ asked
  · exact pair at_ asked

/-- The recorded address has a live native row. -/
def ArpEntryHasRow (s : lm.State) (entry : _root_.Link.Arp.Entry × _root_.Link.Arp.Times) : Prop :=
  ∃ row ∈ s.neighbours.val, row.kept = .Resolved ∧ s.now.val < row.until.val ∧ bytes4 row.address = entry.1.spa

/-- The row behind a recorded address agrees on both addresses and the times. -/
theorem StateInv.arp_entry_exact {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) {entry : _root_.Link.Arp.Entry × _root_.Link.Arp.Times} (member : entry ∈ q.arp.table)
    (hasRow : ArpEntryHasRow s entry) :
    ∃ row ∈ s.neighbours.val, row.kept = .Resolved ∧ s.now.val < row.until.val ∧
      entry = (⟨0x0800, bytes4 row.address, row.link.val.map _root_.Link.ofWire⟩, _root_.Link.Calls.timesOf row) := by
  obtain ⟨row, inside, resolved, live, address⟩ := hasRow
  obtain ⟨when_, held⟩ := inv.nb_resolved_in_table row inside resolved live
  have same := List.inj_on_of_nodup_map inv.table_nodup member held.mem address.symm
  refine ⟨row, inside, resolved, live, ?_⟩
  rw [held.times_eq]
  exact same

/-- Ticks and expiry only remove pairs, and keep the request and failure records. -/
theorem OnlyTime.arp_record {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {events : List _root_.Link.Calls.Ev} {clock : Nat} (just : OnlyTime clock events)
    (runs : Machines.Rfc.Runs (· = q) (_root_.Link.Calls.Step c) events q') :
    q'.arp.table.Sublist q.arp.table ∧ q'.arp.asked = q.arp.asked ∧
      q'.arp.unanswered = q.arp.unanswered ∧ q'.failed4 = q.failed4 := by
  induction runs with
  | nil same => subst same; exact ⟨.refl _, rfl, rfl, rfl⟩
  | @snoc prefix_ prior out ev _ step previous =>
    have retained := previous (fun e member => just e (List.mem_append_left _ member))
    have last := just ev (List.mem_append_right _ (List.mem_singleton_self _))
    rcases last with rfl | ⟨entry, time, rfl⟩
    · obtain ⟨_, _, _, same⟩ := step
      rw [same]
      exact retained
    · obtain ⟨arp, _, shown⟩ := LinkStep.station_iff.mp step
      obtain ⟨_, _, _, same⟩ :
          prior.arp.clock ≤ clock ∧ (entry, time) ∈ prior.arp.table ∧
            time.merged + c.station.timeout ≤ clock ∧
            arp = { prior.arp with table := prior.arp.table.erase (entry, time), clock := clock } :=
        shown.station
      rw [shown.next, same]
      exact ⟨List.erase_sublist.trans retained.1, retained.2⟩

/-- The real tick and flush suffix can only remove entries from the ARP table. -/
theorem OnlyTime.arp_table_sublist {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {events : List _root_.Link.Calls.Ev} {clock : Nat} (just : OnlyTime clock events)
    (runs : Machines.Rfc.Runs (· = q) (_root_.Link.Calls.Step c) events q') :
    q'.arp.table.Sublist q.arp.table :=
  (just.arp_record runs).1

/-- A retained, fresh record still has its live row when read at the returned clock. -/
theorem StateInv.arp_entry_held_at {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) {entry : _root_.Link.Arp.Entry × _root_.Link.Arp.Times} (member : entry ∈ q.arp.table)
    (recorded : ArpEntryHasRow s entry) {now : U64}
    (fresh : now.val < entry.2.merged + s.keep_ms.val) (withinClock : now.val < U64.max) :
    ArpEntryHasRow { s with now } entry := by
  obtain ⟨row, inside, resolved, live, named⟩ := inv.arp_entry_exact member recorded
  obtain ⟨_, saved⟩ := inv.nb_resolved_in_table row inside resolved live
  refine ⟨row, inside, resolved, ?_, (congrArg (fun pair : _root_.Link.Arp.Entry × _root_.Link.Arp.Times => pair.1.spa) named).symm⟩
  change now.val < row.until.val
  rw [saved.until_eq, ← saved.times_eq]
  rw [named] at fresh
  exact Nat.lt_min.mpr ⟨withinClock, fresh⟩

/-- When an operation keeps the native rows, every retained and fresh table entry still has its row. -/
theorem StateInv.arp_table_held_of_fresh_sublist {c c' : _root_.Link.Calls.Config}
    {before after : lm.State} {q q' : _root_.Link.Calls.State}
    (inv : StateInv c before q) (recorded : ∀ entry ∈ q.arp.table, ArpEntryHasRow before entry)
    (returned : StateInv c' after q') (sameRows : after.neighbours = before.neighbours)
    (sameKeep : after.keep_ms = before.keep_ms)
    (retained : q'.arp.table.Sublist q.arp.table)
    (fresh : ∀ entry ∈ q'.arp.table, q'.arp.clock < entry.2.merged + c'.station.timeout)
    (withinClock : after.now.val < U64.max) :
    ∀ entry ∈ q'.arp.table, ArpEntryHasRow after entry := by
  intro entry member
  have old := retained.subset member
  have recent := fresh entry member
  rw [returned.clock_eq, returned.station_timeout, sameKeep] at recent
  simpa only [ArpEntryHasRow, sameRows] using
    inv.arp_entry_held_at old (recorded entry old) recent withinClock

/-- Expiry removes the entries whose previously live rows have reached their deadline. -/
theorem FlushExpiredPost.arp_table_held {c : _root_.Link.Calls.Config} {before : lm.State}
    {q q' : _root_.Link.Calls.State} {events : List _root_.Link.Calls.Ev} {now : U64}
    (inv : StateInv c before q) (recorded : ∀ entry ∈ q.arp.table, ArpEntryHasRow before entry)
    (post : FlushExpiredPost c { before with now } (q.at now.val) events q')
    (withinClock : now.val < U64.max) :
    ∀ entry ∈ q'.arp.table, ArpEntryHasRow { before with now } entry :=
  inv.arp_table_held_of_fresh_sublist recorded post.inv rfl rfl post.table_sublist post.fresh withinClock

#print axioms FlushExpiredPost.arp_table_held

/-- Drop exactly the selected ARP entries when they have no live row in the returned cache. -/
theorem StateInv.forget_entries {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (drop : _root_.Link.Arp.Entry × _root_.Link.Arp.Times → Prop)
    (gone : ∀ entry ∈ q.arp.table, drop entry → ¬ ArpEntryHasRow s entry) :
    ∃ es q',
      Machines.Rfc.Runs (· = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, LinkSilentUntimed c e) ∧ StateInv c s q' ∧
      q' = { q with arp := { q.arp with table := q'.arp.table } } ∧
      q'.arp.table.Sublist q.arp.table ∧
      (∀ entry ∈ q'.arp.table, ¬ drop entry) ∧
      (∀ entry ∈ q.arp.table, ¬ drop entry → entry ∈ q'.arp.table) ∧
      (∀ ev ∈ es, ∃ entry ∈ q.arp.table,
        drop entry ∧ ev = .station (.forget entry.1 entry.2)) ∧
      (∀ entry ∈ q.arp.table, drop entry → .station (.forget entry.1 entry.2) ∈ es) := by
  classical
  generalize len : q.arp.table.length = n
  induction n using Nat.strong_induction_on generalizing q with
  | h n ih =>
    by_cases allKeep : ∀ entry ∈ q.arp.table, ¬ drop entry
    · exact ⟨[], q, .nil rfl, by simp, inv, rfl, List.Sublist.refl _, allKeep, fun _ h _ => h, by simp,
        fun entry member selected => (allKeep entry member selected).elim⟩
    · push Not at allKeep
      obtain ⟨entry, member, removed⟩ := allKeep
      let mid : _root_.Link.Calls.State := { q with arp := { q.arp with table := q.arp.table.erase entry } }
      obtain ⟨step, middle⟩ := inv.forget_unkept_entry member
        (fun row inside resolved live address => gone entry member removed ⟨row, inside, resolved, live, address⟩)
      have shorter : mid.arp.table.length < n := by
        change (q.arp.table.erase entry).length < n
        have positive := List.length_pos_of_mem member
        rw [List.length_erase_of_mem member, ← len]
        omega
      have fromMid : mid.arp.table.Sublist q.arp.table := List.erase_sublist
      obtain ⟨later, q', ran, silent, kept, frame, subset, held, keepLive, forgot, complete⟩ :=
        ih _ shorter middle (fun ea there => gone ea (fromMid.subset there)) rfl
      refine ⟨.station (.forget entry.1 entry.2) :: later, q', ?_, ?_, kept,
        frame, subset.trans fromMid, held, ?_, ?_, ?_⟩
      · have initial : Machines.Rfc.Runs (· = q) (_root_.Link.Calls.Step c) [] q := .nil rfl
        exact runs_append (initial.snoc step) ran
      · intro ev found
        rcases List.mem_cons.mp found with rfl | later
        · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · exact silent ev later
      · intro ea there live
        have distinct : ea ≠ entry := fun eq => live (by rwa [eq])
        exact keepLive ea ((List.mem_erase_of_ne distinct).mpr there) live
      · intro ev found
        rcases List.mem_cons.mp found with rfl | later
        · exact ⟨entry, member, removed, rfl⟩
        · obtain ⟨ea, there, missing, event⟩ := forgot ev later
          exact ⟨ea, fromMid.subset there, missing, event⟩
      · intro ea there selected
        by_cases same : ea = entry
        · subst ea
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (complete ea ((List.mem_erase_of_ne same).mpr there) selected)

/-- With every entry within its timeout, the pair of an address `x` the
cache does not hold is dropped (`Station.Ev.forget`, the bounded-memory
relaxation), so RFC 826's table holds no pair for `x`. -/
theorem StateInv.forget_unkept {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (x : U32)
    (hnot : ∀ n ∈ s.neighbours.val, n.kept = .Resolved → s.now.val < n.until.val → n.address ≠ x)
    (hfresh : ∀ ea ∈ q.arp.table, q.arp.clock < ea.2.merged + c.station.timeout) :
    ∃ es q', ForgetUnkeptPost c s q x es q' := by
  by_cases hex : ∃ ea ∈ q.arp.table, ea.1.spa = bytes4 x
  swap
  · exact ⟨[], q, { runs := .nil rfl,
                    quiet := by simp,
                    clock_eq := rfl, asked_eq := rfl, table_sublist := List.Sublist.refl _,
                    addrs4_eq := rfl,
                    nd_eq := rfl,
                    inv := inv,
                    fresh := hfresh,
                    spa_ne := fun ea hea h => hex ⟨ea, hea, h⟩ }⟩
  obtain ⟨⟨e, a⟩, hmem, hspa⟩ := hex
  let q' : _root_.Link.Calls.State :=
    { q with arp := { q.arp with table := q.arp.table.erase (e, a) } }
  have hnodup : q.arp.table.Nodup := List.Nodup.of_map _ inv.table_nodup
  obtain ⟨hstep, hinv'⟩ := inv.forget_unkept_entry hmem
    (fun n hn hr live eq => hnot n hn hr live (bytes4_inj (eq.trans hspa)))
  refine ⟨[.station (.forget e a)], q', { runs := .snoc (log := []) (.nil rfl) hstep,
                                          quiet := ?_,
                                          clock_eq := rfl, asked_eq := rfl, table_sublist := List.erase_sublist,
                                          addrs4_eq := rfl,
                                          nd_eq := rfl,
                                          inv := hinv',
                                          fresh := fun ea hea => hfresh ea (List.mem_of_mem_erase hea),
                                          spa_ne := ?_ }⟩
  · intro ev hev
    simp only [List.mem_singleton] at hev
    subst hev
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro ea hea heq
    obtain ⟨hne, hin⟩ := (List.Nodup.mem_erase_iff hnodup).mp hea
    exact hne (List.inj_on_of_nodup_map inv.table_nodup hin hmem (by rw [heq, hspa]))

/-- What `forget_if_unheld` gives about `es`, `q'`: as `ForgetUnkeptPost`,
with no pair for `x` left when the cache does not hold `x`. -/
structure ForgetIfUnheldPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (x : U32) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun y => y = q) (_root_.Link.Calls.Step c) es q'
  quiet : (∀ e ∈ es, LinkSilentUntimed c e)
  clock_eq : q'.arp.clock = q.arp.clock
  asked_eq : q'.arp.asked = q.arp.asked
  inv : StateInv c s q'
  fresh : (∀ ea ∈ q'.arp.table, q'.arp.clock < ea.2.merged + c.station.timeout)
  spa_ne : (∀ n ∈ s.neighbours.val, n.kept = .Resolved → s.now.val < n.until.val → n.address ≠ x) →
    ∀ ea ∈ q'.arp.table, ea.1.spa ≠ bytes4 x

/-- With every entry within its timeout, the pair of `x` is dropped when the
cache does not hold `x` (`forget_unkept`); otherwise nothing happens. -/
theorem StateInv.forget_if_unheld {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (x : U32)
    (hfresh : ∀ ea ∈ q.arp.table, q.arp.clock < ea.2.merged + c.station.timeout) :
    ∃ es q', ForgetIfUnheldPost c s q x es q' := by
  by_cases hnot : ∀ n ∈ s.neighbours.val, n.kept = .Resolved → s.now.val < n.until.val → n.address ≠ x
  · obtain ⟨es, q', post⟩ := inv.forget_unkept x hnot hfresh
    exact ⟨es, q', { runs := post.runs, quiet := post.quiet, clock_eq := post.clock_eq, asked_eq := post.asked_eq,
                     inv := post.inv, fresh := post.fresh, spa_ne := fun _ => post.spa_ne }⟩
  · exact ⟨[], q, { runs := .nil rfl, quiet := by simp, clock_eq := rfl, asked_eq := rfl, inv := inv,
                    fresh := hfresh, spa_ne := fun h => absurd h hnot }⟩

/-- Invert a successful Result bind. -/
theorem bind_success {α β : Type} {r : Result α} {f : α → Result β} {y : β}
    (h : (r >>= f) = ok y) : ∃ x, r = ok x ∧ f x = ok y := by
  cases r with
  | ret x => exact ⟨x, rfl, by simpa only [bind_tc_ok] using h⟩
  | vis e k => simp only [bind_tc_vis, vis_not_ok] at h
  | div => simp only [bind_tc_div, div_not_ok] at h

private theorem emit_dad_owed_up_eq (s next : lm.State) (now : U64) (idx : Usize)
    (out written : Slice U8) (run : discovery.Link.emit_dad lm.mem s now idx out = ok (next, written)) :
    next.owed_up_len = s.owed_up_len := by
  unfold discovery.Link.emit_dad at run
  repeat' obtain ⟨_, _, run⟩ := bind_success run
  exact (congrArg (fun result => result.1.owed_up_len) (Result.ok_injective run)).symm

private theorem emit_ns_owed_up_eq (s next : lm.State) (now : U64) (idx : Usize)
    (out written : Slice U8) (run : discovery.Link.emit_ns lm.mem s now idx out = ok (next, written)) :
    next.owed_up_len = s.owed_up_len := by
  unfold discovery.Link.emit_ns at run
  repeat' obtain ⟨_, _, run⟩ := bind_success run
  exact (congrArg (fun result => result.1.owed_up_len) (Result.ok_injective run)).symm

private theorem emit_rs_owed_up_eq (s next : lm.State) (now : U64)
    (out written : Slice U8) (run : discovery.Link.emit_rs lm.mem s now out = ok (next, written)) :
    next.owed_up_len = s.owed_up_len := by
  unfold discovery.Link.emit_rs at run
  repeat' obtain ⟨_, _, run⟩ := bind_success run
  exact (congrArg (fun result => result.1.owed_up_len) (Result.ok_injective run)).symm

private theorem write_nd_ready_owed_up_eq (s next : lm.State) (now : U64)
    (out written : Slice U8) (ready : Bool)
    (run : discovery.Link.write_nd_ready lm.mem s now out = ok (ready, next, written)) :
    next.owed_up_len = s.owed_up_len := by
  unfold discovery.Link.write_nd_ready at run
  obtain ⟨idx, _, run⟩ := bind_success run
  split at run
  · obtain ⟨⟨after, wire⟩, emitted, finished⟩ := bind_success run
    have same : after = next := congrArg (fun result => result.2.1) (Result.ok_injective finished)
    rw [← same]
    exact emit_dad_owed_up_eq s after now idx out wire emitted
  · obtain ⟨idx, _, run⟩ := bind_success run
    obtain ⟨_, _, run⟩ := bind_success run
    split at run
    · obtain ⟨⟨after, wire⟩, emitted, finished⟩ := bind_success run
      have same : after = next := congrArg (fun result => result.2.1) (Result.ok_injective finished)
      rw [← same]
      exact emit_ns_owed_up_eq s after now idx out wire emitted
    · obtain ⟨_, _, run⟩ := bind_success run
      split at run
      · obtain ⟨⟨after, wire⟩, emitted, finished⟩ := bind_success run
        have same : after = next := congrArg (fun result => result.2.1) (Result.ok_injective finished)
        rw [← same]
        exact emit_rs_owed_up_eq s after now out wire emitted
      · exact (congrArg (fun result => result.2.1.owed_up_len) (Result.ok_injective run)).symm

private theorem write_request_owed_up_eq (s next : lm.State) (out written : Slice U8)
    (run : Link.write_request lm.mem s out = ok (next, written)) :
    next.owed_up_len = s.owed_up_len := by
  obtain ⟨at_, count, -, -, same, other⟩ := LinkEffect.write_request_effect lm.mem run
  by_cases none_ : at_ = count
  · rw [same none_]
  · exact (other none_).keeps.owed_up_len

private theorem pop_owed_up_eq (s next : lm.State) (offset : Usize) (item : Owed)
    (run : Link.pop_owed lm.mem s offset = ok (item, next)) :
    next.owed_up_len = s.owed_up_len :=
  (LinkEffect.pop_owed_keeps_parts lm.mem run).owed_up_len

/-- A Link control emission itself neither enqueues nor removes upward records. -/
theorem emit_owed_up_eq (s next : lm.State) (now : U64) (out written : Slice U8)
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      lm.mem s now out = ok (next, written)) :
    next.owed_up_len = s.owed_up_len := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at run
  rw [advance_spec, Std.bind_ok] at run
  generalize clocked : (if callNow now > s.now then callNow now else s.now) = clock at run
  split at run
  · obtain ⟨⟨ready, after, wire⟩, emitted, run⟩ := bind_success run
    simp only [uncurry_apply_pair] at run
    have sameUp := write_nd_ready_owed_up_eq _ after _ out wire ready emitted
    split at run
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact sameUp
    · exact (write_request_owed_up_eq _ _ _ _ run).trans sameUp
  · obtain ⟨⟨item, after⟩, popped, run⟩ := bind_success run
    simp only [uncurry_apply_pair] at run
    have sameUp := pop_owed_up_eq _ after _ item popped
    cases item <;>
      (repeat' obtain ⟨_, _, run⟩ := bind_success run)
    all_goals
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact sameUp

end LinkLayerState
