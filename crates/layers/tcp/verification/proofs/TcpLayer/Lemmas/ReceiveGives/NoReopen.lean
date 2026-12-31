import RfcFormTcpHeldEveryReading
import TcpLayer.Inv.TopInv.OnlyLogged
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # No arrival of a record reopens its connection

`stays_of_logged`: this host gives a SYN that may reopen a connection in TIME-WAIT (RFC 9293 3.6.1) to a
listener (`OnlyLogged.no_reopen`), and a segment rebuilt from a SYN cookie is processed in LISTEN
(`CookieOpensOk`). So no arrival of a record's events reopens the connection of that record. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerReceiveGives

/-- None of the events `tl` of a record is an arrival that reopens its connection. -/
def Stays {M : Type} (tl : List (Tagged M)) : Prop :=
  ∀ r, .received r ∈ proj (entries (tl.map Tagged.ev)) → r.d.action ≠ .reopen

theorem Stays.front {M : Type} {tl₁ tl₂ : List (Tagged M)} (stays : Stays (tl₁ ++ tl₂)) : Stays tl₁ :=
  fun r member => stays r (by
    rw [List.map_append, entries_append, proj_append]; exact List.mem_append_left _ member)

/-- An entry of a log is one of its events, or stands for no protocol event. -/
theorem of_entries {M : Type} {e : Entry M} {l : List (Ev M)} (listed : e ∈ entries l) :
    .entry e ∈ l ∨ .rebuilt e ∈ l ∨ e.event? = none := by
  induction l with
  | nil => cases listed
  | cons head rest ih =>
    have later (listed : e ∈ entries rest) : .entry e ∈ head :: rest ∨ .rebuilt e ∈ head :: rest ∨ e.event? = none :=
      (ih listed).imp (List.mem_cons_of_mem _) (Or.imp_left (List.mem_cons_of_mem _))
    cases head <;> simp only [entries, List.mem_cons] at listed
    · rcases listed with rfl | listed
      · exact .inl List.mem_cons_self
      · exact later listed
    · exact later listed
    · rcases listed with rfl | listed
      · exact .inr (.inr rfl)
      · exact later listed
    · rcases listed with rfl | listed
      · exact .inr (.inl List.mem_cons_self)
      · exact later listed

theorem stays_of_logged {Secret M : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv M)} {cs : Nat → List (Inc M)} {cookies : Option Cookie.Tag}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (logged : OnlyLogged log) (nm : Nat) :
    Stays (subLog nm log) := by
  intro r member
  obtain ⟨e, listed, is⟩ := List.mem_filterMap.mp member
  have event : (Ev.entry e ∈ (subLog nm log).map Tagged.ev ∨ .rebuilt e ∈ (subLog nm log).map Tagged.ev) :=
    (of_entries listed).imp_right fun h => h.resolve_right (by rw [is]; nofun)
  have shape : (∃ m, e = .received r m) ∨ e = .wire (.received r) := by
    cases e with
    | received x m => cases is; exact .inl ⟨m, rfl⟩
    | wire w => cases is; exact .inr rfl
    | user t c => cases c <;> cases is
    | _ => cases is
  have arrival : ∃ m, e = .received r m := by
    refine shape.resolve_right fun wire => ?_
    have named : nm ∈ names log := by
      rcases event with h | h <;> obtain ⟨tag, inside, -⟩ := List.mem_map.mp h <;>
        exact mem_names_of_conn_mem (mem_subLog inside)
    have record := reads.1 nm named
    rw [record.2.2.2.2.2.1] at listed
    obtain ⟨own, ofC, inOwn⟩ : ∃ own, own ∈ (cs nm).map (fun c => c.own) ∧ e ∈ entries own := by
      generalize (cs nm).map (fun c => c.own) = owns at listed
      induction owns with
      | nil => cases listed
      | cons own rest ih =>
        rw [List.flatten_cons, entries_append] at listed
        rcases List.mem_append.mp listed with here | later
        · exact ⟨own, List.mem_cons_self, here⟩
        · obtain ⟨own', inside, h⟩ := ih later
          exact ⟨own', List.mem_cons_of_mem _ inside, h⟩
    obtain ⟨c, inside, rfl⟩ := List.mem_map.mp ofC
    obtain ⟨_, _, _, trace⟩ := record.2.2.2.2.2.2.2.2 c inside
    have := trace.1 e (by unfold Conn.log; rw [entries_append]; exact List.mem_append_right _ inOwn)
    rw [wire] at this
    exact this
  obtain ⟨m, rfl⟩ := arrival
  rcases event with h | h <;> obtain ⟨tag, inside, is⟩ := List.mem_map.mp h
  · exact logged.no_reopen nm tag r m (mem_subLog inside) is
  · obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp (mem_subLog inside)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, action, -⟩ :=
      reads.2.cookieOpensOk.1 i nm tag r m at_ is
    rw [action]
    nofun

end TcpLayerReceiveGives
