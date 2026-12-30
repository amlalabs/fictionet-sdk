import DnsName.Top.TextLoop
import DnsEngine.Effect.Lib.Bind

open Aeneas Aeneas.Std Result fictionet_engine_dns
open Dns.NameText

set_option autoImplicit false

namespace DnsName.Text

/-- On every text the translated reader returns exactly the spelled
name if it fits, and an error otherwise. -/
theorem from_text : FromText := by
  intro text
  obtain ⟨r, run, answer⟩ := DnsEffect.Lib.ok_of_spec
    (text_loop text _ 0#usize 1#usize 0#usize Written.first)
  refine ⟨r, ?_, ?_, ?_⟩
  · have same : core.str.Str.as_bytes text = ok (show Slice U8 from text) := rfl
    rw [names.Name.from_text, same, Std.bind_ok]
    exact run
  · intro nm success
    obtain ⟨n, w, valid, bytes⟩ := answer.sound nm success
    exact ⟨n, w.spells, valid, bytes⟩
  · intro n spelling valid
    exact answer.complete n spelling.walk valid

end DnsName.Text
