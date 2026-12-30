import DnsEngine.Top.Resolver.Program
import DnsEngine.Top.Resolver.ReadMessage

/-! # The data that a program reads

`GivesData mem b sound take`: when a lookup ends with an answer, the program reads the records of its
result from the reply. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P A : Type}

/-- The program finds that `row` is at the name it was given (`Message::is_at`), of the type and class
it asked for. -/
def Finds (msg : message.Message) («name» : names.Name) (q : Dns.Question)
    (row : message.RecordAt) : Prop :=
  message.Message.is_at msg row «name» = ok true ∧
    (q.qclass.val = Dns.RRClass.any ∨ row.class.val = q.qclass.val) ∧
    Dns.QuestionSelectsType q.qtype.val row.kind.val

/-- When `take` answers a lookup with the reply `msg`, and names `name`, the run ends the lookup with
data `rs` that keep the rules on lookups. The rows of `Message::answers` tell the answers of the
reply, and the program finds exactly those of `rs`. `LookupsOk` says that every record of `rs` is one
of the answers. -/
def GivesData (mem : resolver.Memory M L S T C R D P) (b : builder.Builder A) (sound : SettingsOk b)
    (take : resolver.Resolver M L S T C R D P → fictionet_core.Time → fictionet_engine_dns.Route →
      message.Message →
      Result (core.result.Result Taken Refused × resolver.Resolver M L S T C R D P)) : Prop :=
  ∀ (did : List Did) (r r' : resolver.Resolver M L S T C R D P) (now : fictionet_core.Time)
    (route : fictionet_engine_dns.Route) (octets : Slice U8) (msg : message.Message)
    (m : Dns.Message) (handle : U64) («name» : names.Name), Ran mem b did r →
    (∀ asked answer, Did.above (.Lookup asked) answer ∈ did →
      DnsResponderRun.NameOk asked.question.name) →
    ReadFrom octets msg m → take r now route msg = ok (.Ok (.Answer handle «name»), r') →
    ∃ run a request rs answers,
      let ends := run ++ [.ended handle.val (some m) (.data rs)]
      Shows b.addresses (did ++ [.reply now route octets m (some (.Answer handle «name»))]) ends ∧
      LookupsOk (settingsOf b sound) ends ∧
      run[a]? = some (.asked handle.val request) ∧ Live run handle.val a run.length ∧
      message.Message.impl.answers msg = ok answers ∧
      List.Forall₂ (fun row record => Tells msg row record ∧
        (Finds msg «name» request.question row ↔ record ∈ rs)) answers.val m.answer

end DnsResolver
