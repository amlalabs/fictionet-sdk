import StackProofs.Acceptance.Program
import StackProofs.Top.Accept.RecordOf
import TcpLayer.Top.Calls.SetRefused

/-! # The time limit of a dial and its keep-alives, on TCP's record and in the ledger

`LimitsKept g r`: while a dial heard nothing, the last time limit on its record, up to the end that TCP logged, is
the one the ledger has for it (`Program.timeout`). Until that end it is also the one in the options of its socket, which
say too whether keep-alives go. The start has it, and every call keeps it (`CallRan.limitsKept`, LimitsKeptStep.lean). -/

open TcpLayerTopInv TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

/-- A time limit as TCP is asked for it, from the milliseconds of the call. -/
def limitAsked (ms : Nat) : Option Nat := if ms = Aeneas.Std.U64.max then none else some (tcpClampIdleMs ms)

/-- Whether keep-alives go, from the milliseconds of the call. -/
def probesAsked (ms : Nat) : Bool := ms ≠ Aeneas.Std.U64.max

section Record

variable {Message : Type} {a b : List (Tagged Message)}

open Classical in
/-- The record up to the end that TCP logged. -/
noncomputable def untilClosed (record : List (Tagged Message)) : List (Tagged Message) :=
  record.takeWhile fun x => ¬ TcpTop.Closes x.ev

theorem untilClosed_append_open (opens : ∀ x ∈ a, ¬ TcpTop.Closes x.ev) : untilClosed (a ++ b) = a ++ untilClosed b :=
  List.takeWhile_append_of_pos (by simpa using opens)

theorem untilClosed_open (opens : ∀ x ∈ a, ¬ TcpTop.Closes x.ev) : untilClosed a = a :=
  (List.append_nil a).symm ▸ untilClosed_append_open opens

theorem untilClosed_append_closed (closed : ∃ x ∈ a, TcpTop.Closes x.ev) : untilClosed (a ++ b) = untilClosed a := by
  obtain ⟨x, there, closes⟩ := closed
  induction a with
  | nil => cases there
  | cons y rest ih =>
    by_cases here : TcpTop.Closes y.ev
    · simp [untilClosed, here]
    · have later := (List.mem_cons.mp there).resolve_left fun is => here (is ▸ closes)
      simpa [untilClosed, here] using ih later

end Record

structure LimitKept (g : Program) (r : Records) (d : Dial) : Prop where
  onRecord : (TcpTop.limitsOf (untilClosed (recordOf r (tcpNameId d.nm)))).getLast?.getD none =
    limitAsked (limitOf (g.timeout d.handle))
  option : (∀ x ∈ recordOf r (tcpNameId d.nm), ¬ TcpTop.Closes x.ev) →
    g.timeout d.handle = (g.options d.handle).timeout
  probes : (∀ x ∈ recordOf r (tcpNameId d.nm), ¬ TcpTop.Closes x.ev) →
    (TcpTop.probesOf (recordOf r (tcpNameId d.nm))).getLast?.getD false = probesAsked (millisOf (g.options d.handle).keep_alive)

def LimitsKept (g : Program) (r : Records) : Prop :=
  ∀ d ∈ g.dials, (∀ x ∈ recordOf r (tcpNameId d.nm), ¬ TcpTop.Heard x.ev) → LimitKept g r d

theorem LimitsKept.start (s : Settings) : LimitsKept { limit := s.receiveLimit, now := s.started } {} :=
  fun _ dialled => (List.not_mem_nil dialled).elim

end StackAccept
