import StackProofs.Top.Accept.CrossedTcp
import StackProofs.Top.Accept.CrossedUdp
import StackProofs.Top.Accept.IpRulesOfCode
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Accept.TcpRulesOfCode

/-! # The logs of IP, TCP and UDP are allowed by their rules, at every state of every trace

`Crossed.tcp` and `Crossed.udp` of the whole-stack statement, and what `Crossed.lower` says of IP alone:
the layer's log is one its rules allow, and it reads as what passed at the layer's sides. The rules are
the text's at the settings the network was made with.

NOT here: the rest of `Crossed.lower` (Link's log and what Link and IP handed each other) and
`Crossed.datagrams`. `Crossed.upper` is in CrossedUpperRun.lean. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- The clauses, of the records `r`. -/
structure RulesKept (o : Offsets) (s : Settings) (r : Records) : Prop where
  ip : Kept (ipRules s) RfcFormIpReading.ipReading r.ipLog r.ipEvents
  tcp : Kept (tcpRules o s) TcpLayerTopJoin.tcpReadingWithSettle r.tcpLog r.tcpEvents
  udp : Kept (udpRules s) udpReading r.udpRun (ordinaryIn r.udpLog)

/-- They are clauses of the text: `Crossed` gives them. -/
theorem _root_.StackAccept.Crossed.rulesKept {o : Offsets} {s : Settings} {r : Records} (crossed : Crossed o s r) :
    RulesKept o s r := ⟨crossed.lower.upper, crossed.tcp, crossed.udp⟩

/-- A reached state whose model holds the settings has them. -/
theorem RulesKept.of_reached {state : p.State} {m : PublicModel p} {s : Settings} {n : Nat} {r : Records}
    (reached : PublicReached p state m) (holds : HoldsSettings s m) (records : RecordsOf n m r) :
    RulesKept codeOffsets s r where
  ip := by
    rw [ipRules_code, holds.ip, records.ipLog, records.ipEvents]
    exact reached.crossed.ip
  tcp := crossed_tcp reached records (tcpRules_code s) holds.tcp holds.mtu holds.tcpKey holds.cookieKey
  udp := crossed_udp reached records holds.udpFacts holds.udpStart

/-- `RulesKept` at every state of the trace, from the model `m`, for all the records each model has: each
call has a model step to a reached state, and it goes on so for every such step. -/
def RulesKeptFrom (o : Offsets) (s : Settings) :
    {before after : p.State} → PublicTrace p before after → PublicModel p → Prop
  | _, _, .nil _, m => ∀ n r, RecordsOf n m r → RulesKept o s r
  | _, _, @PublicTrace.cons _ _ middle _ call rest, m => (∀ n r, RecordsOf n m r → RulesKept o s r) ∧
    (∃ next seen, call.Valid p m next seen ∧ PublicReached p middle next) ∧
    ∀ next seen, call.Valid p m next seen → PublicReached p middle next → RulesKeptFrom o s rest next

theorem RulesKeptFrom.of_reached (s : Settings) {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p}, PublicReached p before m → HoldsSettings s m →
      RulesKeptFrom codeOffsets s calls m := by
  induction calls with
  | nil state => intro m reached holds n r records; exact .of_reached reached holds records
  | cons call rest ih =>
    intro m reached holds
    exact ⟨fun n r records => .of_reached reached holds records, public_call_steps call reached,
      fun _ _ valid there => ih there (holds.follows valid.follows)⟩

/-- **IP's, TCP's and UDP's rules are kept by the running stack.** A network the public constructor made,
the settings it was made and runs with, any trace of public calls from it: the network has a start model
it is reached at, and for every such model the clauses hold at every state of the trace.
`made_as_run` gives such settings for every start. -/
theorem crossed_rules_run {initial final : p.State} {start : PublicNetStart p initial} {s : Settings}
    (run : MadeAsRun codeOffsets start s) (calls : PublicTrace p initial final) :
    (∃ m, p.InitialModel start m ∧ PublicReached p initial m) ∧
      ∀ m, p.InitialModel start m → PublicReached p initial m → RulesKeptFrom codeOffsets s calls m :=
  ⟨public_net_constructed_reached start, fun _ made reached =>
    .of_reached s calls reached (.of_start run made)⟩

#print axioms crossed_rules_run

end StackAcceptJoin
