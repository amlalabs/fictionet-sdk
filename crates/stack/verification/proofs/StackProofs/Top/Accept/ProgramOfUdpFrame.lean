import StackProofs.Top.Accept.ProgramOfUdpTable

/-! # The UDP table after a call that keeps the rows

The rows are the same but for the options, the error and the reservation of an entry, and no datagram was taken
(`SameUdpRows`). The ledger may differ in these three parts of UDP's sockets, and is true of the new table once it
holds of each entry a handle names (`UdpSocketOf`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The two ledgers say the same of the program's sockets but for the options, the error and the
placed datagram of a UDP socket. -/
structure Program.SameButUdpSockets (g g' : Program) : Prop extends Program.SameTcp g g' where
  udps : g'.udps = g.udps
  port : g'.port = g.port
  bound : g'.bound = g.bound
  next : g'.next = g.next
  udpRows : g'.udpRows = g.udpRows
  permitted : g'.permitted = g.permitted

theorem Program.SameButUdpSockets.set (g : Program) (options : sockets.UdpHandle → sockets.udp.UdpOptions)
    (error : sockets.UdpHandle → Option sockets.udp.UdpError)
    (draft : sockets.UdpHandle → Option (List U8 × List U8 × sockets.udp.UdpTo)) (drafted : sockets.UdpHandle → Nat) :
    Program.SameButUdpSockets g { g with udpOptions := options, udpError := error, draft, drafted } :=
  { Program.SameTcp.refl g with
    udps := rfl, port := rfl, bound := rfl, next := rfl, udpRows := rfl, permitted := rfl }

theorem UdpTableOf.same_rows {p : PublicProfile} {set set' : p.Sockets} {g g' : Program} {r : Records}
    (table : UdpTableOf set g r) (rows : SameUdpRows set set') (same : Program.SameButUdpSockets g g')
    (udp : ∀ h e, UdpNamed set' h e → UdpSocketOf g' h e) (drafted : ∀ h, g'.drafted h ≤ r.ended.length) :
    UdpTableOf set' g' r where
  udps h := by
    rw [same.udps, table.udps h]
    constructor
    · rintro ⟨e, minted, at_, tag⟩
      obtain ⟨e', at', tag', -⟩ := rows.forth _ e at_
      exact ⟨e', minted, at', tag'.trans tag⟩
    · exact fun ⟨_, named⟩ => rows.named named
  udpOnce := by rw [same.udps]; exact table.udpOnce
  udp := udp
  udpRows row e' at' := by
    rw [same.udpRows]
    rcases rows.back row e' at' with ⟨e, at_, -, generation⟩ | ⟨rfl, none_⟩
    · rw [generation]; exact table.udpRows row e at_
    · rw [List.count_eq_zero.mpr fun given => (table.udpGiven row given).elim none_]
      simp [sockets.UdpEntry.EMPTY]
  udpGiven row mem := by
    obtain ⟨e, at_⟩ := table.udpGiven row (same.udpRows ▸ mem)
    exact (rows.forth row e at_).imp fun _ is => is.1
  bound := by rw [same.udps, same.port, same.bound]; exact table.bound
  unbound := by rw [same.port, same.bound, same.permitted]; exact table.unbound
  permitted := by rw [same.udps, same.permitted]; exact table.permitted
  vacant := by rw [same.udps]; exact table.vacant
  next h is := by
    rw [same.next] at is ⊢
    rw [same.udps]
    obtain ⟨held, shown⟩ := table.next h is
    obtain ⟨e, named⟩ := (table.udps h).mp held
    exact ⟨held, shown.same_rows rows named (table.udp h e named).named⟩
  drafted := drafted

/-- The entries stay, and the receive queues only grew. -/
theorem UdpTableOf.same_entries {p : PublicProfile} {set set' : p.Sockets} {g : Program} {r : Records}
    (table : UdpTableOf set g r) (entries : set'.udp.entries = set.udp.entries) (queues : UdpQueuesGrown set set') :
    UdpTableOf set' g r :=
  table.same_rows (.of_entries entries queues) (.set g _ _ _ _)
    (fun h e named => table.udp h e ⟨named.1, by simpa only [UdpEntryAt, entries] using named.2.1, named.2.2⟩)
    table.drafted

end StackAccept
