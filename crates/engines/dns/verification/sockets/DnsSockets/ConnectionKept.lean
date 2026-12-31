import DnsSockets.ProgramKept
import DnsSockets.ServedMessages
import StackProofs.Acceptance.SendsWhatFits

/-! # One call of the documented program, and the connection that it serves

`At` is what holds of the connection on `socket` between two calls: the replies that were written are those to the messages that were taken, but
for the call to `send` or `consume` that comes next. `At.next` is one more call of the program. The octets that `peek_slice` shows are the next
ones of the client (`shown`), and a send within the room that `status` showed is taken whole (`fits`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsLoaded
open StackAccept (ProgramCall)
open StackAccept.OnePair (wrote took)
open fictionet_stack.sockets (TcpHandle)

set_option autoImplicit false

namespace DnsSockets

/-- The connection that the program is about to read or write. -/
def Next.on : Next → Option TcpHandle
  | .room socket _ | .write socket .. | .take socket _ => some socket
  | _ => none

open Classical in
/-- The octets of a call that are on `socket`. -/
noncomputable def onSocket {α : Type} (socket : TcpHandle) : Option (TcpHandle × List α) → List α
  | some (h, octets) => if h = socket then octets else []
  | none => []

variable {S : Type} {server : Calls S} {service : Service} {limits : responder.Limits} {udp : Nat} {loads : Loads} {socket : TcpHandle}
  {calls : List ProgramCall} {asked written : List U8} {taken : Nat} {doing doing' : Doing S} {call : ProgramCall}

/-- What the client asked has its replies in `written`, up to the octet `count`. -/
def AnsweredTo (Says : Dns.Bytes → Option Dns.Bytes → Prop) (asked written : List U8) (count : Nat) : Prop :=
  ∃ messages replies, Answered Says asked written count messages replies

/-- After the calls `calls`, the client has written `asked`, and the program has written `written` and taken `taken` octets. -/
inductive At (Says : Dns.Bytes → Option Dns.Bytes → Prop) (socket : TcpHandle) (calls : List ProgramCall) (asked written : List U8) (taken : Nat) :
    Doing S → Prop
  | away {doing : Doing S} {count : Nat} (is : doing.next.on ≠ some socket) (answered : AnsweredTo Says asked written count) (within : taken ≤ count)
      (all : socket ∉ doing.gaveUp → taken = count) : At Says socket calls asked written taken doing
  | room {s : S} {queries : List U8} {gaveUp : List TcpHandle} (serves : socket ∉ gaveUp) (answered : AnsweredTo Says asked written taken)
      (next : queries <+: asked.drop taken) : At Says socket calls asked written taken ⟨s, .room socket queries, gaveUp⟩
  | write {s : S} {replies : List U8} {count : Usize} {gaveUp : List TcpHandle} {status : fictionet_stack.sockets.tcp.TcpStatus}
      (serves : socket ∉ gaveUp) (answered : AnsweredTo Says asked written taken) (then_ : AnsweredTo Says asked (written ++ replies) (taken + count.val))
      (last : .reads (.tcpStatus socket (.Ok status)) ∈ calls.getLast?)
      (room : replies.length ≤ status.send_capacity.val - status.send_queue.val) :
      At Says socket calls asked written taken ⟨s, .write socket replies count, gaveUp⟩
  | take {s : S} {count : Usize} {gaveUp : List TcpHandle} (serves : socket ∉ gaveUp) (answered : AnsweredTo Says asked written (taken + count.val)) :
      At Says socket calls asked written taken ⟨s, .take socket count, gaveUp⟩

variable {Says : Dns.Bytes → Option Dns.Bytes → Prop}

/-- What the client writes comes behind what it wrote before. -/
theorem At.more {asked' : List U8} (at_ : At Says socket calls asked written taken doing) (more : asked <+: asked') :
    At Says socket calls asked' written taken doing := by
  have grows {written count} : AnsweredTo Says asked written count → AnsweredTo Says asked' written count :=
    fun ⟨messages, replies, answered⟩ => ⟨messages, replies, { answered with first := answered.first.trans (more.map _) }⟩
  cases at_ with
  | away is answered within all => exact .away is (grows answered) within all
  | room serves answered next => exact .room serves (grows answered) (next.trans (more.drop _))
  | write serves answered then_ last room => exact .write serves (grows answered) (grows then_) last room
  | take serves answered => exact .take serves (grows answered)

/-- What was written are replies, and what was taken are messages that have theirs. -/
theorem At.answers (at_ : At Says socket calls asked written taken doing) : AnswersConnection Says asked written taken := by
  obtain ⟨count, ⟨messages, replies, answered⟩, within⟩ : ∃ count, AnsweredTo Says asked written count ∧ taken ≤ count := by
    cases at_ with
    | away _ answered within => exact ⟨_, answered, within⟩
    | room _ answered | write _ answered => exact ⟨_, answered, le_rfl⟩
    | take _ answered => exact ⟨_, answered, Nat.le_add_right _ _⟩
  exact ⟨messages, replies, answered.says_, answered.first, answered.wrote, answered.count ▸ within⟩

/-- A call that wrote and took nothing on `socket`. -/
private theorem At.silent {room : TcpHandle → List U8} (wrote_ : onSocket socket (wrote room call) = []) (took_ : onSocket socket (took call) = [])
    (at_ : At Says socket calls asked written taken doing) :
    At Says socket calls asked (written ++ onSocket socket (wrote room call)) (taken + (onSocket socket (took call)).length) doing := by
  simpa [wrote_, took_] using at_

/-- **One more call of the documented program.** -/
theorem At.next (says_ : ServesWhatItAnswers server) (keeps : KeepsEveryQuery server) (counts : CountsWhatIsThere server)
    (loaded : Given server limits udp loads doing.server) (mine : service.tcp socket)
    (at_ : At (SaysToMessage server limits udp loads service.tcpRoom) socket calls asked written taken doing)
    (may : Documented server service doing call doing')
    (shown : ∀ {most octets}, call = .tcpShown socket most (.Ok octets) → octets <+: asked.drop taken)
    (fits : ∀ {status replies sent}, .reads (.tcpStatus socket (.Ok status)) ∈ calls.getLast? → call = .tcpSend socket replies (.Ok sent) →
      sent.val = min replies.length (status.send_capacity.val - status.send_queue.val)) (room : TcpHandle → List U8) :
    At (SaysToMessage server limits udp loads service.tcpRoom) socket (calls ++ [call]) asked (written ++ onSocket socket (wrote room call))
      (taken + (onSocket socket (took call)).length) doing' := by
  by_cases on : doing.next.on = some socket
  · cases at_ with
    | away is => exact absurd on is
    | room serves answered next =>
      cases may with
      | noStatus => exact .silent rfl rfl (.away (by simp [Next.on]) answered le_rfl fun _ => rfl)
      | serve isStream isOut isBuffer isRoom long ran =>
        obtain ⟨messages, replies, before⟩ := answered
        have then_ : AnsweredTo _ _ _ _ := (long ▸ before).serve says_ keeps counts loaded isStream isOut isBuffer ran next
        rw [long] at then_
        refine .silent rfl rfl ?_
        split
        next none_ => exact .take serves (by simpa [none_] using then_)
        next =>
          refine .write serves ⟨messages, replies, before⟩ then_ (by rw [List.getLast?_concat]; rfl) ?_
          have := (counts loaded isStream isOut isBuffer ran).2
          rw [List.length_take]
          omega
    | write serves answered then_ last room =>
      cases may with
      | notWritten => exact .silent rfl rfl (.away (by simp [Next.on]) answered le_rfl fun _ => rfl)
      | write =>
        simp only [wrote, took, onSocket, ↓reduceIte, fits last rfl, Nat.min_eq_left room, List.take_length]
        exact .take serves then_
    | take serves answered =>
      cases may with
      | take =>
        simp only [wrote, took, onSocket, ↓reduceIte, List.append_nil, List.length_replicate]
        exact .away (by simp [Next.on]) answered le_rfl fun _ => rfl
      | notTaken =>
        exact .silent rfl rfl (.away (by simp [Next.on]) answered (Nat.le_add_right _ _) fun serves => absurd List.mem_cons_self serves)
  · cases at_ with
    | away _ answered within all =>
      cases may with
      | @queries _ _ here _ _ _ serves =>
        refine .silent rfl rfl ?_
        by_cases is : here = socket
        · subst is
          obtain rfl := all serves
          exact .room serves answered (shown rfl)
        · exact .away (by simpa [Next.on] using is) answered within all
      | serve => exact .silent rfl rfl (.away (by split <;> exact on) answered within all)
      | elsewhere other =>
        refine .silent ?_ ?_ (.away on answered within all) <;> cases call <;> simp only [wrote, took, onSocket] <;> (try split) <;> grind [Elsewhere]
      | notTaken => exact .silent rfl rfl (.away (by simp [Next.on]) answered within fun serves => all fun gone => serves (.tail _ gone))
      | write => exact .silent (ite_eq_right fun is => on (congrArg some is)) rfl (.away on answered within all)
      | take => exact .silent rfl (ite_eq_right fun is => on (congrArg some is)) (.away (by simp [Next.on]) answered within all)
      | _ => exact .silent rfl rfl (.away (by simp [Next.on]) answered within all)
    | _ => exact absurd rfl on

end DnsSockets
