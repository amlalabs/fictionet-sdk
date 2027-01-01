import DnsEngine.Effect.Resolver.Built
import DnsEngine.Lemmas.Resolver.Story.Agrees

/-! # A new resolver agrees with the run -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P A : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P} {b : builder.Builder A} {ok_ : SettingsOk b}

theorem agrees_new (lawful : MemoryLawful mem) {now : fictionet_core.Time}
    {arenas : resolver.Arenas M L S T C R D P}
    (call : builder.Builder.build_in mem b now arenas = ok (.Ok r)) {t : Tables}
    (tables : TablesOf mem r t) : Agrees b ok_ r t [.clock (now.micros.val / 1000)] none := by
  obtain ⟨opened, now_, draw, _, tables', -, addresses, ports, conns, -, free⟩ := built_ok lawful call
  rw [← opened]
  cases tables.unique tables'
  have first : ∀ (i : Nat) e, [Event.clock r.opened.val][i]? = some e → e = .clock r.opened.val :=
    fun i e at_ => by simpa using List.mem_of_getElem? at_
  constructor
  · exact ⟨(built_rfc _ _ _ _ _ call).2, addresses, ports⟩
  · rw [now_]; rfl
  · constructor
    · refine ⟨fun a h request at_ => (nomatch first a _ at_), fun i h event => ?_⟩
      rcases event with ⟨_, _, at_⟩ | ⟨_, _, at_⟩ <;> cases first i _ at_
    · exact fun slot x at_ used => absurd (free slot x at_) used
    · exact fun a h request at_ => (nomatch first a _ at_)
    · exact fun slot _ x _ at_ _ used => absurd (free slot x at_) used
    · exact fun _ _ _ _ => nofun
    · constructor
      · exact fun slot x at_ live => nomatch (free slot x at_).symm.trans live
      · exact fun slot _ x _ _ at_ _ live => nomatch (free slot x at_).symm.trans live
  · refine ⟨fun i j one two key at_ _ has => ?_, fun conn mem => .free (conns conn mem)⟩
    simp [HasKey, conns one (List.mem_of_getElem? at_)] at has
  · exact fun _ is_ => nomatch draw.symm.trans is_
  · exact fun i key at_ => nomatch first i _ at_
  · exact fun slot x at_ used => absurd (free slot x at_) used
  · exact fun i h route s at_ => nomatch first i _ at_

end DnsResolver
