import Http1SpecDone.Fixes
import Http1SpecDone.Room
import Http1SpecDone.Recovery
import Http1SpecDone.Extra
import Http1SpecDone.Refines

/-!
# HTTP/1 spec-done checks

The four checks that make the HTTP/1 engine spec done, each proved over the
definitions of `Http1EngineSpec` and `Http1ProtoSpec` as they stand:

1. memory bound (`Http1SpecDone.Memory`);
2. the engine spec refines the protocol spec (`Http1SpecDone.Refines`: the statement `HttpSpec.SpecDone.Refines`, not proved yet);
3. interface agreement with the byte stream below, the application above, the
   codec seam and `specs/http-semantics` (`Http1SpecDone.Interface*`);
4. no deadlock (`Http1SpecDone.Deadlock`).

Each file is imported here once it builds.
-/
