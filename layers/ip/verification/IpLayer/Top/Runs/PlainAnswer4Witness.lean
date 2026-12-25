import IpLayer.Top.InitialState
import IpLayer.Top.Runs.PlainAnswer4

/-! Two fragments bring the first 8 octets of an Echo Request, each with its own identifier and sequence number.
The message with the numbers of one of them keeps `PlainAnswer4`. The message with the identifier of one and the
sequence number of the other does not, though `Reassembles` takes it.
An Information Request that is answered does not keep it either. -/

open IpLayerBuild (initialWholeState)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop.PlainAnswer4Witness

def echo (identifier sequence : UInt8) : List UInt8 := [8, 0, 0, 0, 0, identifier, 0, sequence]

def message (data : List UInt8) : List UInt8 :=
  [0x45, 0, 0, 28, 0, 7, 0, 0, 64, 1, 0, 0, 10, 0, 1, 9, 10, 0, 1, 1] ++ data

def fragments : List Fragment :=
  [{ start := 0, bytes := echo 1 1, more := false, ecn := 0 },
    { start := 0, bytes := echo 2 2, more := false, ecn := 0 }]

def key : Key := .v4 [10, 0, 1, 9] [10, 0, 1, 1] 1 7

def host : Whole.State := { initialWholeState 4 4 with
  reasm := [(key, { first := 0, deadline := 30, fragments, last := some 8, zero := none, abandoned := false })] }

/-- The event that puts `data` together and answers it with one message. -/
def answered (data : List UInt8) : Whole.Ev :=
  .completeReasmIcmp4 1 key (message data) .unicast .none .discard [⟨[], [], 0⟩]

theorem one_fragment : PlainAnswer4 host (answered (echo 1 1)) :=
  ⟨by decide, _, List.mem_singleton_self _, _, List.mem_cons_self, rfl, by decide⟩

theorem mixed_reassembles : Reassembles fragments 8 (echo 1 2) := by
  refine ⟨rfl, fun pos byte held => ?_⟩
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp held
  have small : pos < 8 := by simpa [echo] using inside
  interval_cases pos <;> cases held <;> decide

theorem mixed_refused : ¬ PlainAnswer4 host (answered (echo 1 2)) := by
  rintro ⟨-, r, held, f, inside, _, block⟩
  cases List.mem_singleton.mp held
  rcases List.mem_pair.mp inside with rfl | rfl <;> revert block <;> decide

theorem information_refused : ¬ PlainAnswer4 host
    (.icmp4 1 (message [15, 0, 0, 0, 0, 1, 0, 1]) .unicast .none .discard [⟨[], [], 0⟩]) :=
  fun plain => plain (by decide)

end IpLayerTop.PlainAnswer4Witness
