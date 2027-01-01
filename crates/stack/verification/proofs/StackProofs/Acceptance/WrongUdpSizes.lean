import StackProofs.Acceptance.Tells

/-! # Queues of another size than the program asked for

Each UDP socket has the queues it was opened with, and is judged by its own. Refused are

* a stack that opens a socket for queues of 9,000 octets on ones of 1,500, whether its record says so
  (`other_queues_refuted`) or says 9,000 and it then turns down a datagram that would fit (`own_size_refuted`);
* a stack that judges a send by the queues of another socket on the same port (`own_size_refuted`, `small_refuses`);
* a stack that asks for a datagram longer than the whole queue again later (`small_waits_refuted`);
* a stack that changes the queues of an open socket (`taken_away_refuted`);
* a stack that turns down every opening though its storage refused nothing (`refuses_every_opening_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

variable {s : Settings} {r : Records} {g : Program} {addressing : iface.Addressing} {now : Nat}

/-- The program asked for 9,000 octets, and in UDP's run the socket has 1,500. -/
theorem other_queues_refuted {o : Offsets} {more : Records} {g' : Program} {step : Step} {h : sockets.UdpHandle}
    (atOpen : s.udpAtOpen = true) (call : step.call = .udpAdd ⟨4#usize, 9000#usize⟩ (.Ok h))
    (has : (UdpLayerTop.octetsNow s.udpFacts.sockets (r.and more).udpRun)[h.row.val]? = some 1500) : ¬ Tells o s r more g g' step := by
  rintro ⟨⟨-, udp, -⟩, -, -, -, inForce⟩
  rw [call] at udp
  obtain ⟨-, -, -, -, -, sizes, asked, rfl⟩ := udp
  rw [UdpQueuesAt, ite_eq_left atOpen] at asked
  have size := inForce h List.mem_cons_self
  simp [UdpSizesInForce, has, put, asked] at size

/-- The storage refused nothing, a handle can name one place more, and the queues asked for are ones a socket can have:
then the socket is opened. -/
theorem refuses_every_opening_refuted {denied : Denied → Prop} {sends : List Datagram} {calls : List UdpCall} {g' : Program}
    {buffers : sockets.layout.UdpBuffers} {e : sockets.Full} (atOpen : s.udpAtOpen = true) (gave : ∀ what, ¬ denied what)
    (few : udpPlacesNow s r ≤ U32.max) (fit : UdpBuffersFit buffers) :
    ¬ TellsUdp s r addressing now denied sends calls g g' (.udpAdd buffers (.Err e)) := by
  rintro ⟨-, -, -, _ | ⟨-, -, no⟩ | no⟩
  · next stays => exact (stays atOpen).elim (gave _) few.not_gt
  · exact gave _ no
  · exact no fit

variable {small large : sockets.UdpHandle} {to_ : sockets.udp.UdpTo}

/-- A socket with queues of 9,000 octets and nothing waiting may not turn down 1,460 octets for want of room, though
another socket on the same port has 1,452. -/
theorem own_size_refuted {slot : Usize} {port : U16} (at_ : g.port large = some (slot, port))
    (size : g.udpQueues large = ⟨4#usize, 9000#usize⟩) (idle : waiting r slot = []) :
    ¬ DatagramRefused s r g addressing now large 1460 to_ .WouldBlock := by
  intro refused
  cases refused with
  | full _ _ there _ no =>
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans there))
    simp [idle, size] at no

/-- The socket with 1,452 octets has room for 1,460 at no time, so it says that they are too many. -/
theorem small_refuses (size : g.udpQueues small = ⟨2#usize, 1452#usize⟩) :
    DatagramRefused s r g addressing now small 1460 to_ .TooLarge :=
  .never (by simp [size])

/-- It may not say that it has room later. -/
theorem small_waits_refuted (size : g.udpQueues small = ⟨2#usize, 1452#usize⟩) :
    ¬ DatagramRefused s r g addressing now small 1460 to_ .WouldBlock := by
  intro refused
  cases refused with
  | full _ _ _ fits => simp [size] at fits

/-- The queues of a socket the program has stay as they are, whatever it calls. -/
theorem taken_away_refuted {g' : Program} {step : Step} {h : sockets.UdpHandle} (has : h ∈ g'.udps)
    (other : ∀ buffers answer, step.call ≠ .udpAdd buffers answer) (octets : Nat) (done : Bool) :
    ¬ TellsQueues s [⟨h.row.val, octets, done⟩] g' step.call := by
  intro tells
  obtain ⟨-, ⟨-, -, none_⟩ | ⟨buffers, answer, is, -⟩⟩ := tells _ (List.mem_singleton_self _)
  · exact none_ h has rfl
  · exact other _ _ is

end StackAccept
