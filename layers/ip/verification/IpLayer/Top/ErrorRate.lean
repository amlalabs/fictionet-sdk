import IpLayer.Effect.Configured
import IpLayer.Effect.HostNew
import IpLayer.Effect.New
import IpLayer.Lemmas.Queue.LimitTake
import IpLayer.Lemmas.Queue.SlotPush
import IpLayer.Top.Form.Taken

/-! # The errors IP owes, and the rate they keep to

`ErrorsCounted limit now past`: IP has counted the ICMPv4 errors it owed at the times `past`. A proof above IP carries it
from call to call and never opens it: a new layer has counted none (`new`), and one that leaves the count alone
keeps it (`kept`). What `v4.refused` does to it is said beside that call (`ReportAnswer`). `ErrorsWithin` says how many
errors IP has counted at most; after nine or fewer the next one is within the rate (`allows`).

An ICMPv6 error that needs no message may go without one (`reject6_without_message`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The limit on the rate of ICMPv4 errors has counted those owed at the times `past`, none later than the tick of `now`. -/
def ErrorsCounted (limit : icmp.Limit) (now : Nat) (past : List Nat) : Prop :=
  LimitInv limit past ∧ limit.last.val / 100 ≤ now / 100

/-- IP as it is made and configured has counted none. -/
theorem ErrorsCounted.new {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {config : Config} {limits : memory.Limits}
    {arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {made ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (run : Ip.new mem config limits arenas = ok (some made)) (configured : Ip.configured mem made = ok ip) (now : Nat) :
    ErrorsCounted ip.host.limit4 now [] := by
  obtain ⟨_, after⟩ := (IpEffect.configured_effect mem made ip).mp configured
  have same : ip.host.limit4 = made.host.limit4 := by rw [after.outEq]; rfl
  cases IpEffect.ip_new_to_run mem config limits arenas _ run with
  | created _ _ _ _ hostNew _ hostIs =>
    obtain ⟨_, host⟩ := (IpEffect.host_new_effect _ _ _ _ _ _ _ _ _).mp hostNew
    obtain ⟨fresh, counts⟩ := limitInv_new
    have none_yet : ip.host.limit4 = { tokens := 10#u64, last := 0#u64 } := by
      rw [same, hostIs]
      dsimp only
      rw [host.outEq]
      exact Library.ok_inj (host.limitCall.symm.trans fresh)
    rw [none_yet]
    exact ⟨counts, by simp⟩

/-- A call that leaves the count alone keeps it. -/
theorem ErrorsCounted.kept {limit limit' : icmp.Limit} {now later : Nat} {past : List Nat}
    (counted : ErrorsCounted limit now past) (le : now ≤ later) (same : limit' = limit := by rfl) :
    ErrorsCounted limit' later past := by
  rw [same]
  exact ⟨counted.1, counted.2.trans (Nat.div_le_div_right le)⟩

/-- IP has counted at most `n` ICMPv4 errors, whenever that was. -/
def ErrorsWithin (limit : icmp.Limit) (n : Nat) : Prop := limit.tokens.val ≤ 10 ∧ 10 ≤ limit.tokens.val + n

/-- A new count is of no error. -/
theorem ErrorsCounted.within {limit : icmp.Limit} {now : Nat} (none_yet : ErrorsCounted limit now []) :
    ErrorsWithin limit 0 := by
  refine ⟨none_yet.1.tokens_le, ?_⟩
  by_contra few
  obtain ⟨t, _, same⟩ := none_yet.1.tight (by omega)
  simp only [List.filter_nil, List.length_nil] at same
  omega

/-- After at most nine errors the rate allows one more. -/
theorem ErrorsCounted.allows {limit : icmp.Limit} {now : U64} {past : List Nat} {n : Nat}
    (counted : ErrorsCounted limit now.val past) (within : ErrorsWithin limit n) (few : n ≤ 9) :
    Icmp6RateLimited 9 1 ((past ++ [now.val]).map (· / 100)) := by
  obtain ⟨_, _, took⟩ := limit_take_spec limit past now counted.1 counted.2
  obtain ⟨_, _, run, _, _, left⟩ := limit_take_spends limit now within.1
  cases Library.ok_inj (took.run.symm.trans run)
  exact (took.allowed_true (left (by have := within.2; omega))).2

/-- The rules let the host refuse a packet without a message when its error needs none. -/
theorem reject6_without_message {wide cfg : HostConfig} {p : List UInt8} {now : Nat} {past : List Nat} {group : Bool}
    {e : Ipv6Error} {limit : icmp.Limit} (addressed : Addressed6 wide p)
    (wrong : Ipv6HasError (protocolConfig6 cfg) p e) (quiet : e.AllowedReport (v6IsMulticast (v6Dst p)) .silent)
    (limited : LimitInv limit past) (reached : limit.last.val ≤ now) :
    Reject6From wide cfg ipChoices now past p group e none := by
  refine ⟨addressed, none, ⟨wrong, by decide, by decide, ?_, limited.rate_limited, .inl (not_not.mpr quiet)⟩, trivial⟩
  intro tick member
  obtain ⟨sent, inside, rfl⟩ := List.mem_map.mp member
  exact (limited.past_le_last sent inside).trans (Nat.div_le_div_right reached)

#print axioms ErrorsCounted.new
#print axioms ErrorsCounted.kept
#print axioms reject6_without_message

end IpLayerTop
