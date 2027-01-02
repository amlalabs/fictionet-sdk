import StackProofs.Top.Accept.NewTcpSocket
import StackProofs.Top.Accept.StandsWith
import StackProofs.Top.Accept.TransportsRest

/-! # A program that was given no place for a socket

`StandsWith.unused`: no entry of TCP or of UDP is in use, so when TCP owes no reply the transports have nothing to send. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records}

/-- A socket that the program has or that left its row was given a place. -/
def PlacesGiven (g : Program) : Prop := g.tcpRows = [] → g.tcps = [] ∧ g.leaving = []

theorem PlacesGiven.step {told : Program} {more : Records} {step : Step} (given : PlacesGiven g) (tells : TellsOne o s r more g told step) : PlacesGiven told := by
  obtain ⟨tcp, udp, interface⟩ := tells
  generalize step.call = call at tcp udp interface
  unfold PlacesGiven at given ⊢
  cases call <;> try (obtain rfl := interface rfl; exact given)
  case tcpAdd answer =>
    rcases answer with ⟨⟩ | _
    · obtain ⟨-, -, -, -, _, -, rfl⟩ := tcp
      exact nofun
    · exact tcp.2.1 ▸ given
  case udpBind answer =>
    rcases answer with ⟨⟩ | _
    · obtain ⟨-, -, -, _, _, -, -, -, -, -, rfl⟩ := udp
      exact given
    · exact udp.2.2.1 ▸ given
  all_goals (try rename_i answer; rcases answer with answer | answer)
  all_goals simp only [TellsTcp, TellsUdp] at tcp udp
  all_goals grind [Program.opened, Program.ending, Program.withoutTcp, Program.withoutUdp]

private theorem at_of_mem {α : Type} {es : Slice α} {e : α} (member : e ∈ es.val) : ∃ i : Usize, es[i]? = some e := by
  obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp member
  obtain ⟨at_, same⟩ := slice_index_usize es inside
  exact ⟨at_, by rw [slice_getElem?_eq_val, same, List.getElem?_eq_getElem inside]⟩

section
variable (stands : StandsWith o s n state m g r) (given : PlacesGiven g) (none_ : g.tcpRows = [])
include stands given none_

theorem StandsWith.tcp_free {es : Slice sockets.TcpEntry}
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref state.sockets.tcp.entries = ok es) (i : Usize)
    {e : sockets.TcpEntry} (here : es[i]? = some e) : e.state = .Free := by
  obtain ⟨_, _, _, again, length, most⟩ := stands.table.seated.sized
  cases Library.ok_inj (read.symm.trans again)
  rw [slice_getElem?_eq_val] at here
  have inside := (List.getElem?_eq_some_iff.mp here).1
  have small : i.val < 2 ^ 32 := by have : es.val.length = es.length := rfl; omega
  have at_ : TcpEntryAt state.sockets (UScalar.ofNatCore i.val small) e :=
    ⟨es, read, by rw [UScalar.ofNatCore_val_eq]; exact here⟩
  cases is : e.state with
  | Free => rfl
  | Named =>
    have mine := (stands.program.tcps ⟨e.tag, _⟩).mpr ⟨e, (stands.table.tagged.each es read i e here).tag is, at_, rfl⟩
    rw [(given none_).1] at mine
    cases mine
  | Leaving =>
    obtain ⟨_, left, -⟩ := stands.program.leaving _ e at_ is
    rw [(given none_).2] at left
    cases left

theorem StandsWith.tcp_none : state.sockets.tcp.count = 0#usize := by
  obtain ⟨es, read, count, untagged⟩ := stands.table.ready.entries.read
  refine UScalar.eq_of_val_eq (count.trans (List.countP_eq_zero.mpr fun e member => ?_))
  obtain ⟨i, here⟩ := at_of_mem member
  simp [untagged i e here (by rw [stands.tcp_free given none_ read i here]; nofun)]

theorem StandsWith.unused (udps : g.udpRows = []) (owed : state.sockets.tcp.host.owed_len = 0#usize) : SocketsUnused state where
  clock := stands.tcpDue.clock
  owed
  unnamed i row slot := by
    obtain ⟨es, _, read, -⟩ := p.storage.tcpEntries state.sockets.tcp.entries
    exact stands.table.free es read i row (fun _ here => stands.tcp_free given none_ read i here) slot
  udp := by
    obtain ⟨capacity, -, ⟨entries, read, length, count, facts⟩, few⟩ : ∃ capacity, UdpSocketOccupiedTable p.udp state.sockets.udp capacity :=
      ⟨_, stands.reached.udp.carrier.table⟩
    refine UScalar.eq_of_val_eq (count.trans ((udpOccupiedCount_eq_zero _).mpr fun e member => ?_))
    obtain ⟨i, here⟩ := at_of_mem member
    have at_ := (slice_getElem?_eq_val _ _).symm.trans here
    have inside : i.val < capacity.val := (List.getElem?_eq_some_iff.mp at_).1.trans_eq length
    have zero := stands.program.udpRows (UScalar.ofNatCore i.val (inside.trans_le few)) e ⟨entries, read, by rwa [UScalar.ofNatCore_val_eq]⟩
    rw [udps] at zero
    have fact := facts i e inside here
    split at fact
    · exact (fact.1 (UScalar.eq_of_val_eq zero)).elim
    · assumption
    · exact (fact.1 (UScalar.eq_of_val_eq zero)).elim

end

end StackAccept
