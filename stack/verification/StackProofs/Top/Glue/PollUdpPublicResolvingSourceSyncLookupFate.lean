import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupRows
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupState

/-! # Where each entry queued before a slow sync went -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section Rows

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsFt (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- A row whose lookup has not failed loses nothing to lookups. -/
theorem PublicSourceDrain.row_kept {mem : memory.Memory UM U P Rows Addr} {n : Usize} {now : U64} {u last : UdpState}
    {gone : Usize → Nat} {entries entries' : List PublicSourceEntry} {lookups lookups' : ColdWildcardLookups}
    {drops : List PublicSourceDrop}
    (drain : PublicSourceDrain mem now n u gone entries lookups drops last entries' lookups')
    (causes : ∀ d ∈ drops, ∃ token, d.cause = .lookup token) {i : Usize}
    (wait : ∀ sock, (uRowsFt mem).row u.rows i = ok (some sock) → sock.wait_v6 ≠ .Failed) :
    publicSourceDropsAt drops i = [] := by
  induction drain with
  | done _ => rfl
  | pull _ _ scan _ ih =>
    rw [publicSourceDropsAt_append]
    cases scan with
    | occupied no _ => exact (no rfl).elim
    | nothing _ _ _ same_ =>
      subst same_
      exact ih (fun d hd => causes d (List.mem_append_right _ hd)) wait
    | took d _ drop =>
      obtain ⟨token, cause⟩ := causes d (List.mem_append_left _ List.mem_cons_self)
      obtain ⟨sock, _, _, _, _, read, _, _, _, holds, _⟩ := drop.head
      rw [cause] at holds
      have other : d.slot ≠ i := fun here => wait sock (here ▸ read) holds.1
      rw [publicSourceDropsAt_cons, ite_eq_right other]
      exact ih (fun d hd => causes d (List.mem_append_right _ hd)) fun sock read =>
        wait sock ((drop.other i (Ne.symm other)).symm.trans read)

/-- Failed lookups take at most one entry of a row, its first. -/
theorem PublicSourceDrain.row_lookup {mem : memory.Memory UM U P Rows Addr} {n : Usize} {now : U64}
    {u last : UdpState} {gone : Usize → Nat} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {drops : List PublicSourceDrop}
    (drain : PublicSourceDrain mem now n u gone entries lookups drops last entries' lookups')
    (causes : ∀ d ∈ drops, ∃ token, d.cause = .lookup token) (i : Usize) :
    publicSourceDropsAt drops i = [] ∨ ∃ d, publicSourceDropsAt drops i = [d] ∧
      (d.occ.isSome → ∃ hop, d.cause = .lookup (some hop) ∧ lookups i = .failed hop) := by
  induction drain with
  | done _ => exact .inl rfl
  | pull _ _ scan rest ih =>
    have later := ih fun d hd => causes d (List.mem_append_right _ hd)
    rw [publicSourceDropsAt_append]
    cases scan with
    | occupied no _ => exact (no rfl).elim
    | nothing => exact later
    | took d _ drop =>
      rw [publicSourceDropsAt_cons]
      by_cases here : d.slot = i
      · subst here
        obtain ⟨token, cause⟩ := causes d (List.mem_append_left _ List.mem_cons_self)
        obtain ⟨sock, _, _, _, _, _, after, _, _, holds, _⟩ := drop.head
        rw [cause] at holds
        have none_ := rest.row_kept (fun d hd => causes d (List.mem_append_right _ hd)) (i := d.slot)
          fun sock' read => by
            obtain rfl := Option.some.inj (Library.ok_inj (after.symm.trans read))
            exact fun no => nomatch no
        refine .inr ⟨d, by rw [none_, ite_eq_left rfl]; rfl, fun some_ => ?_⟩
        obtain ⟨occ, eq⟩ := Option.isSome_iff_exists.mp some_
        have token_ := holds.2.2
        rw [eq] at token_
        obtain ⟨hop, rfl, was⟩ := token_
        exact ⟨hop, cause, was⟩
      · rw [ite_eq_right here]
        rw [show (ColdWildcardLookups.set _ d.slot .none) i = _ from Function.update_of_ne (Ne.symm here) ..] at later
        exact later

end Rows

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : PublicSourceHistory}

/-- Every entry queued before the sync, at its own row and index, went exactly one
way. -/
theorem PublicSourceSynced.fate {s : iface.InterfaceOf R MB} {ss ss' : Sockets}
    {pre post : List PublicSourceDrop} {esPre esPost : List RetainedUdpEvent} {oldAddrs : UdpEffect.AddressLists}
    (synced : PublicSourceSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    (initial : history.OnRows udp c₀ facts₀ n ss) {e : PublicSourceEntry} (queued : e ∈ history.entries) :
    PublicSourceEntryFate (udpSyncLive s.stack) history pre post e := by
  obtain ⟨_, _, _, st⟩ := initial
  obtain ⟨_, _, _, _, _, _, first, later, entries₁, _, _, _, _, drain₁, _, _, _, scan, drain₃, rfl, _⟩ := synced.stages
  have at_ := publicSourceOccAt_of_mem st.body.ordered queued
  have count := publicSourceGone_append pre (first ++ later) e.slot
  by_cases early : e.pos < publicSourceGone pre e.slot
  · rcases drain₁.row_lookup synced.preLookup e.slot with none_ | ⟨d, single, lost⟩
    · unfold publicSourceGone at early; rw [none_] at early; exact (Nat.not_lt_zero _ early).elim
    have one : publicSourceGone pre e.slot = 1 := by unfold publicSourceGone; rw [single]; rfl
    have pos : e.pos = 0 := by omega
    obtain ⟨dpos, docc⟩ := drain₁.occs (i := e.slot) (k := 0) (d := d) (by rw [single]; rfl)
    have own : d.occ = some e.occ := by rw [docc, ← pos]; exact at_
    obtain ⟨hop, cause, was⟩ := lost (by rw [own]; rfl)
    have member : d ∈ publicSourceDropsAt pre e.slot := by rw [single]; exact List.mem_singleton.mpr rfl
    obtain ⟨taken, slot⟩ := List.mem_filter.mp member
    exact .refused d hop taken (by simpa using slot) (by rw [dpos, pos]) pos own cause was single
  by_cases over : e.pos < publicSourceGone (pre ++ (first ++ later)) e.slot
  · have lt : e.pos - publicSourceGone pre e.slot < (publicSourceDropsAt (first ++ later) e.slot).length := by
      change _ < publicSourceGone (first ++ later) e.slot; omega
    have back : publicSourceGone pre e.slot + (e.pos - publicSourceGone pre e.slot) = e.pos := by omega
    obtain ⟨d, turn⟩ : ∃ d, (publicSourceDropsAt (first ++ later) e.slot)[e.pos - publicSourceGone pre e.slot]? =
        some d := ⟨_, List.getElem?_eq_getElem lt⟩
    -- The call that wrote the limits took the first of them, and the pulls the rest.
    obtain ⟨dpos, docc⟩ : d.pos = e.pos ∧
        d.occ = publicSourceOccAt entries₁ e.slot (e.pos - publicSourceGone pre e.slot) := by
      have turn' := turn
      rw [publicSourceDropsAt_append] at turn'
      by_cases here : e.pos - publicSourceGone pre e.slot < (publicSourceDropsAt first e.slot).length
      · rw [List.getElem?_append_left here] at turn'
        obtain ⟨a, b⟩ := scan.occs turn'
        exact ⟨a.trans back, b⟩
      · have le := Nat.le_of_not_lt here
        rw [List.getElem?_append_right le] at turn'
        obtain ⟨a, b⟩ := drain₃.occs turn'
        rw [publicSourceGone_append] at a
        rw [scan.left.1, publicSourceOccAt_afterDrops] at b
        have eq : publicSourceGone first e.slot + (e.pos - publicSourceGone pre e.slot -
            (publicSourceDropsAt first e.slot).length) = e.pos - publicSourceGone pre e.slot := by
          unfold publicSourceGone at le ⊢; omega
        rw [eq] at b
        exact ⟨by rw [a, Nat.add_assoc, eq]; exact back, b⟩
    rw [drain₁.left.1, publicSourceOccAt_afterDrops, back, at_] at docc
    obtain ⟨taken, slot⟩ := List.mem_filter.mp (List.mem_of_getElem? turn)
    exact .unfit d _ _ taken (by simpa using slot) dpos docc (synced.postSize _ taken) back.symm turn
  · have le := Nat.le_of_not_lt over
    refine .kept (e.pos - publicSourceGone (pre ++ (first ++ later)) e.slot) (Nat.sub_add_cancel le).symm
      (List.mem_map_of_mem (mem_publicSourceAfterDrops.mpr ?_)) fun pos => ?_
    · rw [PublicSourceEntry.at_pos, PublicSourceEntry.at_slot, PublicSourceEntry.at_at, Nat.sub_add_cancel le,
        e.at_self]
      exact queued
    · exact ite_eq_left (by omega)

#print axioms PublicSourceSynced.fate

end StackGlue.Poll
