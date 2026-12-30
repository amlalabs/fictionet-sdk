import StackProofs.OnePair.ListenerNumbers
import StackProofs.OnePair.Logs
import StackProofs.Top.Accept.TcpRulesOfCode
import TcpLayer.Top.Calls.ListenerAnswered
import TcpLayer.Top.Calls.TakenOver

/-! # The number of a connection that answers a SYN

`AnswersNumbered`: at a host that sends no cookies, a connection without an active OPEN that takes a SYN in the call `i` of the run
answers with the number of the clock in that call. If the SYN ended a connection in TIME-WAIT between the same ends, and the clock's
number is not past the last one of that connection, it answers with the number 2 past that last one (`PastEnded`). -/

open Machines.Streams (Side)
open TcpProtoSpec (Rx entries lt32 ourSyns peerSyn proj sndState twSynMayReopen)
open TcpProtoSpec.HostCalls (tcpNameId)

set_option autoImplicit false

namespace StackAccept.OnePair

/-- The SYN `rx`, which `c` took in the call `i`, ended a connection `c'` in TIME-WAIT between the same ends, with the events `old`. The
clock's number at `time` is not past the last number that `c'` used, and `seq` is 2 past that. -/
def PastEnded (run : Run) (host : Host) (c : Conn) (i : Nat) (rx : Rx) (time : Nat) (seq : UInt32) : Prop :=
  ∃ c' old chosen, c'.nm ≠ c.nm ∧ host.Has run.length c' ∧ c'.inc.pair = c.inc.pair ∧
    old ++ [.closed rx.t .handOff] <+: proj (host.log c' (i + 1)) ∧
    twSynMayReopen rx.d.timestampOffer c'.inc.agreed old rx.seg = true ∧
    TcpTop.clockNumber host.settings.tcpKey c.inc.pair time = some chosen ∧
    let last := (sndState c'.inc.agreed old).nxt - 1
    lt32 last chosen = false ∧ seq = last + 2

/-- Each SYN of a connection without an active OPEN, that took the SYN `rx` in the call `i`, has the clock's number in that call, or the
one of `PastEnded`. -/
def AnswersNumbered (run : Run) (e : Side) (host : Host) : Prop :=
  host.settings.cookieKey = none → ∀ c, host.Has run.length c → (∀ t here b route, .user t (.openActive here b route) ∉ entries c.inc.log) →
    ∀ i step rx, run[i]? = some (e, step) → peerSyn (proj (host.log c i)) = none → peerSyn (proj (host.log c (i + 1))) = some rx →
      ∀ syn ∈ ourSyns (proj (host.log c run.length)),
        TcpTop.clockNumber host.settings.tcpKey c.inc.pair step.now.toNat = some syn.header.seq ∨
          PastEnded run host c i rx step.now.toNat syn.header.seq

variable {shows : ∀ p, Shows p} {run : Run} {e : Side} {ran : Ran shows (callsOf run e)} {host : Host}

theorem OnRecord.tcp_mono (on : OnRecord codeOffsets run e ran host) {i j : Nat} (le : i ≤ j) (within : j ≤ run.length) :
    host.tcp i <+: host.tcp j := by
  induction j, le using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j _ ih => exact (ih (Nat.le_of_succ_le within)).trans (on.tcp_grows within)

theorem AnswersNumbered.of_calls (on : OnRecord codeOffsets run e ran host) {states : List (Program × Records)}
    (before : ∀ i ≤ run.length, states[(callsOf (run.take i) e).length]? = some (host.before i))
    (numbers : ListenerNumbers host.settings (callsOf run e) states (host.before run.length).2)
    (rules : TcpTop.RecordRules (host.tcp run.length)) : AnswersNumbered run e host := by
  intro plain c has passive i step rx turn unknown known syn sent
  obtain ⟨micros, clock, numbered⟩ := numbers plain
  have within : i < run.length := (List.getElem?_eq_some_iff.mp turn).1
  have reads := on.reads
  rw [tcpHost_code, plain] at reads
  rw [plain] at numbered
  obtain ⟨q, x, m, from_, upTo, there, is, now, time, number⟩ := numbered.answers rules reads has.1 has.2 passive
    (((((host.log_begins c run.length).filterMap _).filterMap _).map _).filter _ |>.subset sent)
    (on.tcp_mono within.le le_rfl) (on.tcp_mono within le_rfl) unknown known
  obtain ⟨later, calls⟩ := callsOf_take run e (i + 1)
  have grown := callsOf_succ turn e
  simp only [↓reduceIte] at grown
  have after := before (i + 1) within
  rw [grown, List.length_append, List.length_singleton] at after
  rw [clock _ step _ _ (by rw [calls, grown, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl)
    (before i within.le) after q _ x rx m there from_ upTo is now time] at number
  refine number.imp_right fun ⟨last, chosen, taken, clocked, behind, seq⟩ => ?_
  obtain ⟨who, k, z, old, other, named, at_, pair, eligible, rfl, over⟩ := taken.on_record reads
  exact ⟨⟨who, k, z⟩, old, chosen, fun is => other (is ▸ rfl), ⟨named, at_⟩, pair, over _ (on.tcp_mono within le_rfl) upTo,
    eligible, clocked,
    behind, seq⟩

#print axioms AnswersNumbered.of_calls

end StackAccept.OnePair
