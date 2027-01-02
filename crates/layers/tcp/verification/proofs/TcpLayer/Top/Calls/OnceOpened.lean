import TcpLayer.Top.Calls.OpeningOfRow
import TcpLayer.Top.Calls.StaysHalfOpen

/-! # A step does not open a connection that was there

`unopened_of_stays`: a connection whose SYN the peer has not acknowledged, and that was there before a call which takes one segment
at most, is opened by no event of the call. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerLate TcpLayerReceiveGives TcpRowKept

set_option autoImplicit false

namespace TcpTop

section Record

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {tl₁ tl₂ : List (Tagged Msg)}
  {xs ys : List (Inc Msg)} {s₁ s₂ : Inc Msg → Nat → List (Option Bool)} {h₁ h₂ : Inc Msg → Bool} {c₀ c : Inc Msg}

/-- A connection of a listener's record that has begun has taken its SYN. -/
theorem known_of_listens (one : CodeRead cfgOf secret tolPpm tl₁ xs s₁ h₁)
    (two : CodeRead cfgOf secret tolPpm (tl₁ ++ tl₂) ys s₂ h₂)
    (old : c₀ ∈ xs) (begun : HasBegun (entries c₀.log)) (inside : c ∈ ys) (listens : openedPassively (entries c.log) = true) :
    (peerSyn c₀.proto).isSome = true := by
  rcases begun with ⟨t, here, b, route, dialled⟩ | ⟨rx, m, took, initial, process⟩
  · obtain ⟨k, at₀⟩ := List.mem_iff_getElem?.mp old
    obtain ⟨j, atC⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨x, first, is⟩ := open_events_first one.reads one.openFirst one.passiveFirst k c₀ at₀ _
      (user_entry_mem (rebuilt_call_not_mem one.reads at₀) dialled) rfl
    refine (listens_false two.reads two.openFirst two.passiveFirst ?_ is.symm atC (List.prefix_refl _) (beq_iff_eq.mp listens)).elim
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp first).1]; exact first
  · refine List.find?_isSome.mpr ⟨rx, List.mem_filterMap.mpr ⟨.received rx, List.mem_filterMap.mpr ⟨_, took, rfl⟩, rfl⟩, ?_⟩
    have syn : rx.seg.isSyn = true := by
      unfold Segment.isInitialSyn at initial; unfold Segment.isSyn; simp_all
    simp [syn, process]

/-- A connection that asked for its end before the call is no new one. -/
theorem same_count_of_closed (one : CodeRead cfgOf secret tolPpm tl₁ xs s₁ h₁)
    (two : CodeRead cfgOf secret tolPpm (tl₁ ++ tl₂) ys s₂ h₂) (last₀ : xs.getLast? = some c₀) (live₀ : ended c₀.proto = false)
    (known₀ : (peerSyn c₀.proto).isSome = true) (last : ys.getLast? = some c) (closed : (entries c.log).any Entry.closeCall = true)
    (unasked : (entries (tl₂.map Tagged.ev)).any Entry.closeCall = false) : xs.length = ys.length := by
  have at₀ : xs[xs.length - 1]? = some c₀ := by rwa [← List.getLast?_eq_getElem?]
  have proto₀ : c₀.proto = pevs c₀ := by
    rw [proto_eq_carried_append_pevs, carried_quiet one.reads one.stays one.cleanListen at₀, List.nil_append]
  obtain ⟨y, _, ext, _, _, atY, -, -, -, events, -⟩ :=
    cut one.reads two.reads one.cleanReopen one.cleanListen last₀ fun none_ => by simp [proto₀, none_, peerSyn, rxs] at known₀
  have insideY := (List.getElem?_eq_some_iff.mp atY).1
  have some_ : 0 < xs.length := List.length_pos_of_mem (List.mem_of_getElem? at₀)
  by_contra other
  -- The connection before it ended in the call, so all of its own events are of the call.
  have over := ended_of_lt_pred two.reads.2.1 atY (by omega)
  have grown : ext ≠ [] := fun none_ => by
    rw [proto_eq_carried_append_pevs, carried_quiet two.reads two.stays two.cleanListen atY, List.nil_append, events, none_,
      List.append_nil, ← proto₀, live₀] at over
    cases over
  obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp last
  have told := two.reads.2.2.2.2.2.1
  rw [List.map_append, List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton] at told
  obtain ⟨more, its⟩ : c.own <:+ tl₂.map Tagged.ev := by
    refine List.suffix_of_suffix_length_le ⟨_, told.symm⟩ (List.suffix_append _ _) (Nat.le_of_not_lt fun long => ?_)
    have early : (front.map fun z => z.own).flatten <+: tl₁.map Tagged.ev :=
      List.prefix_of_prefix_length_le ⟨_, told.symm⟩ (List.prefix_append _ _) (by
        have := congrArg List.length told
        simp only [List.length_append] at this; omega)
    obtain ⟨rest, early⟩ := early
    have same := front_events one.reads two.reads one.cleanReopen one.cleanListen (xs.length - 1) (by omega)
    have size : xs.length ≤ front.length := by simp at insideY other; omega
    rw [List.getElem?_append_left (by omega)] at atY
    rw [List.take_append_of_le_length (by omega)] at same
    rw [one.reads.2.2.2.2.2.1] at early
    have shown := congrArg (fun l => (proj (entries l)).length) early
    simp only [Uniq.entries_append, proj_append, List.length_append, proj_entries_flatten, flatten_split_at atY,
        flatten_split_at at₀, same,
      events] at shown
    rw [show xs.drop (xs.length - 1 + 1) = [] from List.drop_eq_nil_of_le (by omega)] at shown
    have := List.length_pos_iff.mpr grown
    simp at shown; omega
  obtain ⟨k, atC⟩ := List.mem_iff_getElem?.mp (List.mem_of_getLast? last)
  rw [Conn.log, Uniq.entries_append, List.any_append, no_close_of_proj (by
    rw [carried_quiet two.reads two.stays two.cleanListen atC]; exact fun _ no => nomatch no), Bool.false_or] at closed
  rw [← its, Uniq.entries_append, List.any_append, closed, Bool.or_true] at unasked
  cases unasked

/-- A CLOSE on a record is a call that the host took. -/
theorem unasked_of_untold {nm : Nat} {es : List (CallsEv Msg)} (untold : es.flatMap CallsEv.above = [])
    (two : CodeRead cfgOf secret tolPpm (tl₁ ++ subLog nm (toHostLog es)) ys s₂ h₂) :
    (entries ((subLog nm (toHostLog es)).map Tagged.ev)).any Entry.closeCall = false := by
  refine Bool.eq_false_iff.mpr fun asked => ?_
  obtain ⟨e, inside, close⟩ := List.any_eq_true.mp asked
  obtain ⟨v, there, of_⟩ := TcpLayerReceiveGives.mem_entries.mp inside
  obtain ⟨x, logged, rfl⟩ := List.mem_map.mp there
  obtain ⟨c, member, here⟩ := mem_subLog_hostLog logged
  have silent := List.flatMap_eq_nil_iff.mp untold c member
  have rebuilt (is : x.ev = .rebuilt e) : False := by
    have told := two.reads.2.2.2.2.2.1
    have mine : x.ev ∈ (tl₁ ++ subLog nm (toHostLog es)).map Tagged.ev := by
      rw [List.map_append]; exact List.mem_append_right _ there
    rw [told] at mine
    obtain ⟨_, own, mine⟩ := List.mem_flatten.mp mine
    obtain ⟨z, among, rfl⟩ := List.mem_map.mp own
    obtain ⟨k, atZ⟩ := List.mem_iff_getElem?.mp among
    obtain ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ := rebuilt_segment_of_reads two.reads atZ (List.mem_append_right _ (is ▸ mine)) <;> cases close
  obtain ⟨_, _, v⟩ := x
  cases c with
  | host he =>
    cases he with
    | conn n y =>
      obtain ⟨-, rfl⟩ : n = nm ∧ _ = y := by simpa [toHostLog, subLog] using here
      cases v with
      | entry u =>
        obtain rfl := List.mem_singleton.mp of_
        cases e with
        | user _ call =>
          cases call <;> first
            | (cases close; done)
            | simp [CallsEv.above, HostEv.above, Tagged.above, Ev.above] at silent
        | _ => cases close
      | rebuilt u => exact rebuilt (List.mem_singleton.mp of_ ▸ rfl)
      | _ => grind [entries, Entry.closeCall]
    | _ => simp [toHostLog, subLog] at here
  | release | localSetting | abortOwe => cases silent
  | _ =>
    simp only [toHostLog, subLog] at here
    first
      | cases here
      | (repeat' split at here) <;> simp_all [entries] <;> grind [entries, subLog, Entry.closeCall]

end Record

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow}
  {l es : List (CallsEv Msg)} {h h' : List LayerEv} {i : Usize} {old row : conn.Conn Bf Rn} {now : Nat}

/-- **A connection that was there is not opened.** -/
theorem unopened_of_stays (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (prior : SlotSome mem s i old) (slot : SlotSome mem s' i row) (same : row.generation = old.generation)
    (four₀ : HasFourTuple old.state) (four : HasFourTuple row.state) (begins : row.send.una = row.send.iss)
    (stays : Stays default row old)
    (call : QuietCall now (subLog (slotRecordId i row) (toHostLog es)))
    (untold : es.flatMap CallsEv.above = [])
    (heeds : old.incarnation.state = .SynReceived → HeedsIcmp l (slotRecordId i old) old) :
    ∀ e ∈ es, opens (slotRecordId i row) e = false := by
  refine unopened_of_record ?_
  have here : slotRecordId i row = slotRecordId i old := by unfold slotRecordId; rw [same]
  have record : subLog (slotRecordId i row) (toHostLog (l ++ es)) = subLog (slotRecordId i row) (toHostLog l) ++
      subLog (slotRecordId i row) (toHostLog es) := by
    rw [toHostLog_append, TcpLayerTopRecoverable.subLog_append]
  obtain ⟨_, reads₀, rows₀, -⟩ := rel.witness
  obtain ⟨_, reads, rows, -⟩ := rel'.witness
  obtain ⟨c₀, active₀, -⟩ := active_of_open rows₀.1 prior (fun closed => by rw [closed] at four₀; exact four₀)
  have named : slotRecordId i row ∈ names (toHostLog l) := here ▸ active₀.in_names
  have named' := toHostLog_append l es ▸ TcpLayerTopFrameToListen.mem_names_append.mpr (.inl named)
  obtain ⟨c, active, -⟩ := active_of_open rows.1 slot (fun closed => by rw [closed] at four; exact four)
  have one := CodeRead.of_host rel.only_logged rel.opened reads₀ rows₀.1 named
  have two := CodeRead.of_host rel'.only_logged rel'.opened reads rows.1 named'
  rw [record] at two
  have matched := active.2.2.2
  have inside := List.mem_of_getLast? active.2.2.1
  have begun := begun_of_match matched active.2.1
  cases opened : row.opened with
  | Active =>
    refine unopened_of_dialled two (fun none_ => subLog_ne_nil _ named none_) active.2.2.1
      ((passive_or_active two inside begun).resolve_left fun passive => ?_)
    have := matched.settings_sync.2.2.2.2.2.2.2.2.2
    rw [passive, opened] at this
    cases this
  | Passive =>
    have passive : openedPassively (entries c.log) = true := by
      have := matched.settings_sync.2.2.2.2.2.2.2.2.2
      rwa [opened] at this
    have known₀ : (peerSyn c₀.proto).isSome = true := by
      have inside₀ := List.mem_of_getLast? (here ▸ active₀.2.2.1)
      have unlistening : listening (entries c₀.log) = false := active₀.2.2.2.listening_eq.trans (by
        cases state : old.state <;> first | rfl | (rw [state] at four₀; exact four₀.elim))
      exact known_of_listens one two inside₀ (begun_of_unlistening one inside₀ active₀.2.2.2.not_ended
        (begun_of_match active₀.2.2.2 active₀.2.1) unlistening) inside passive
    have closing (asked : row.send.fin ≠ .None) :=
      TookBefore.unopened (nm := slotRecordId i row) two
        (.of_still_open one two (same_count_of_closed one two (here ▸ active₀.2.2.1)
          active₀.2.2.2.not_ended known₀ active.2.2.1 ((matched.fin_called_iff four).mp asked) (unasked_of_untold untold two))
              (here ▸ active₀.2.2.1) known₀)
    rcases (rows.1.syn_una_iss_sync i row slot four).2 begins with state | state | state | state
    · exact (Bool.false_ne_true (((matched.live_sync four).2 state).symm.trans passive)).elim
    · obtain ⟨number, lasts⟩ := stays opened (.inr state)
      have opened₀ : old.opened = .Passive := (congrArg (·.2.2.2.2) number).symm.trans opened
      have state₀ := (lasts.opening (.inr state)).resolve_left fun state₀ => by
        have passive₀ := active₀.2.2.2.settings_sync.2.2.2.2.2.2.2.2.2
        rw [opened₀] at passive₀
        exact Bool.false_ne_true (((active₀.2.2.2.live_sync four₀).2 state₀).symm.trans passive₀)
      exact fun x inside => (stays_half_open rel rel' prior slot same named .refl state₀ state opened stays call
          (.inr (here ▸ heeds state₀)) x inside).1
    · exact closing (matched.fin_in_closing (.inl state))
    · exact closing (matched.fin_in_closing (.inr (.inr (.inl state))))

end TcpTop
