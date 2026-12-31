import DnsEngine.Effect.Responder.Stream.Serve
import DnsEngine.Lemmas.Responder.Lift
import DnsEngine.Lemmas.Responder.Writes.Framed
import DnsEngine.Top.Loaded.Counts

/-! # The server that runs counts only octets that are there

Each message that `serve` takes is whole in the stream, and each reply that it writes had room in `out`. It holds for every memory that a program
gives the server. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsEffect.Responder.Stream

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- `serve` from any point where the counts are within the stream and `out`, which stays as long as it was. -/
theorem serves_counts {stream : Slice U8} {ask : responder.Ask} {st fin : ServeState M Z R B O S X} {turn : Usize} {stop : responder.stream.Stop}
    (walk : DnsEffect.Responder.Stream.Serves MI stream ask st turn fin stop) (inStream : st.consumed.val ≤ stream.length)
    (inOut : st.written.val ≤ st.out.length) :
    fin.consumed.val ≤ stream.length ∧ fin.written.val ≤ fin.out.length ∧ fin.out.length = st.out.length := by
  induction walk with
  | dropped _ framed _ moved _ _ ih =>
    obtain ⟨-, inside, -⟩ := framed_deframe framed inStream
    exact ih (by simp only; omega) inOut
  | replied _ framed _ _ view wrote advanced moved _ _ ih =>
    obtain ⟨-, inside, -⟩ := framed_deframe framed inStream
    have frame := frame_written inOut view wrote
    obtain ⟨consumed, written, same⟩ := ih (by simp only; omega) (by simp only [frame.same_length, advanced]; exact frame.room)
    exact ⟨consumed, written, same.trans frame.same_length⟩
  | unwritten _ _ _ _ view wrote =>
    obtain ⟨unchanged, -⟩ := frame_refused inOut view wrote
    exact ⟨inStream, unchanged ▸ inOut, congrArg _ unchanged⟩
  | _ => exact ⟨inStream, inOut, rfl⟩

/-- **`serve` counts only octets that are there.** -/
theorem engine_counts : CountsWhatIsThere (engine MI) := by
  intro _ _ _ s _ stream out buffer _ _ ask _ _ _ _ _ run
  cases (serve_effect MI s stream out buffer ask _).mp run with
  | run walk consumed written _ =>
    obtain ⟨inStream, inOut, same⟩ := serves_counts walk (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨consumed ▸ inStream, by rw [written]; exact same ▸ inOut⟩

end DnsLoaded
