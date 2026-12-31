import RfcFormTcpCalls
import RfcFormTcpR3FourTuple

/-! # Witnesses for a RELEASE that leaves its connection open

A host that takes the RELEASE of a live connection, on which no CLOSE was
called, without the CLOSE is refused in every state (`open_release_rejected`),
whichever event it logs the call with. `left_open_rejected` is one such host:
two dials that sent their SYN (`r3c9PosLog`), and a RELEASE of the second that
closes nothing, logged as `release` or as an entry of the connection. The same
RELEASE with the CLOSE is allowed. -/

namespace TcpProtoSpec
namespace ReleaseWitness

open HostForm HostCalls R3Witnesses

theorem open_release_rejected {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag} {l rest : List (CallsEv Message)}
    {e : CallsEv Message} {t nm : Nat} {x : Tagged Message} {cs : Nat → List (Inc Message)}
    {c : Inc Message} {evs : List (Ev Message)}
    (alone : toHostLog [e] = [.conn nm x]) (release : x.ev = .entry (.user t .release))
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs cookies)
    (now : current (cs nm) (subLog nm (toHostLog l)).length = some (c, evs))
    (live : connectionLive c.agreed (entries evs) c.start.isReopened = true)
    (unclosed : (entries evs).any Entry.closeCall = false) :
    ¬ ReleaseClosesOk cfgOf secret tolPpm cfg (l ++ e :: rest) cookies := by
  intro ok
  have closed := ok l.length e t nm x (by simp) alone release
  rw [List.take_left] at closed
  exact absurd (closed cs reads c evs now live) (by simp [unclosed])

private def opened : List (CallsEv Unit) := r3c9PosLog.map .host

theorem left_open_rejected (rest : List (CallsEv Unit)) :
    ∀ e ∈ [.release 3 2 false, .host (.conn 2 ⟨none, none, .entry (.user 3 .release)⟩)],
      ¬ (HostCalls.form Unit (fun secret => .all (exWireCfgOf secret)) 0 0 ecfg).Allowed (opened ++ e :: rest) := by
  intro e logged allowed
  have alone : toHostLog [e] = [.conn 2 ⟨none, none, .entry (.user 3 .release)⟩] := by
    fin_cases logged <;> rfl
  exact open_release_rejected (l := opened) (cs := r3c9PosCs) alone rfl r3c9Pos_reads rfl rfl rfl
    allowed.2.2.2.2.2.2.2.2

theorem closed_allowed : ReleaseClosesOk (fun secret => .all (exWireCfgOf secret)) 0 0 ecfg
    (opened ++ [.release 3 2 true]) none := by
  intro i e t nm x found alone release
  match i with
  | 0 | 1 | 2 | 3 => cases found; cases alone; cases release
  | 4 => cases found; cases alone
  | i + 5 => cases found

end ReleaseWitness
end TcpProtoSpec
