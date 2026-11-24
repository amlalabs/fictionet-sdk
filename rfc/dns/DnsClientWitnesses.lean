import DnsAuditWitnesses

/-!
# Witnesses for the resolver rules on CNAME loops and query sources

Each rule has a positive witness (a concrete result or source the rule
allows, on the rule's own branch) and a negative witness (a concrete result
or source aimed at the rule's requirement, which the rule refuses):

* a CNAME loop in the answer is not handed to the application as data
  (`ResolverCnameLoopSignalledRecommended`, RFC 1034 3.6.2);
* a query leaves from the source address the IP layer selects for its
  server (`QuerySourceSelected`, RFC 6724 5 rule 2, RFC 1122 3.3.4.3).
-/

namespace Dns.ClientWitnesses

open Dns.Run Dns.Resolver Dns.Satisfiable

@[simp] def qN : Name := nm ["q", "ex"]
@[simp] def bN : Name := nm ["b", "ex"]
@[simp] def loopQ : Question := ⟨qN, 1, 1⟩
@[simp] def qToB : RR := ⟨qN, 5, 1, 60, .cname bN⟩
@[simp] def bToQ : RR := ⟨bN, 5, 1, 60, .cname qN⟩
@[simp] def bA : RR := ⟨bN, 1, 1, 60, .a 0x05060708⟩

/-- A reply whose answer holds the loop q → b → q and an address at b. -/
@[simp] def loopReply : Message := ⟨hdr 30 true 0 false false 0, [loopQ], [qToB, bToQ, bA], [], []⟩

/-- The answer of `loopReply` holds a CNAME loop from the question. -/
theorem loop_in : CnameLoopIn loopQ loopReply.answer := by
  refine ⟨[qToB], bToQ, qN, ?_, ?_, rfl, ⟨qToB, by simp, rfl⟩⟩
  · intro r hr
    simp at hr
    rcases hr with rfl | rfl <;> simp
  · simp only [List.cons_append, List.nil_append, CnameChainFrom]
    exact ⟨rfl, rfl, rfl, bN, rfl, rfl, rfl, rfl, qN, rfl, trivial⟩

/-- RFC 1034 3.6.2: signalling the loop as a temporary failure meets the
rule. -/
theorem loop_signalled :
    ResolverCnameLoopSignalledRecommended loopQ loopReply .temporaryFailure :=
  fun _ _ h => by cases h

/-- RFC 1034 3.6.2: handing the address at b to the application as data
fails the rule. -/
theorem loop_as_data :
    ¬ ResolverCnameLoopSignalledRecommended loopQ loopReply (.data [bA]) :=
  fun h => h loop_in [bA] rfl

/-- The IP layer's choice for an off-link server: the global address
2001:db8::10, not the link-local fe80::1. -/
def select : Bytes → Option Bytes := fun _ =>
  some [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x10]

def offLinkServer : Bytes := [0x20, 0x01, 0x48, 0x60, 0x48, 0x60, 0, 0, 0, 0, 0, 0, 0, 0, 0x88, 0x88]

/-- RFC 6724 5 rule 2: the query to the off-link server leaves from the
global address the IP layer selects. -/
theorem source_selected :
    QuerySourceSelected select offLinkServer
      [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x10] :=
  fun _ h => by simp [select] at h; exact h

/-- RFC 6724 5 rule 2: the query to the off-link server leaving from the
link-local address fe80::1 fails the rule. -/
theorem source_link_local :
    ¬ QuerySourceSelected select offLinkServer
      [0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro h
  have := h _ rfl
  simp at this

end Dns.ClientWitnesses
