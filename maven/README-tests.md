# Maven example runners

Run `./test.sh` to build all five examples with Maven and JDK 11 or later.
The compiler plugin is pinned and uses `--release 11`; no global Maven/JDK
configuration is changed. Unit-test-bearing examples pin Surefire, require
tests to be discovered, and do not ignore test failures.

All four formerly disabled runners already passed under the installed Maven
3.9.9 and JDK 21 before restoration. Their build configuration is now explicit,
obsolete-target/deprecation diagnostics are addressed, and they are enabled
again. Every child starts from a clean build and cleans generated output on
normal completion or command/test failure. Missing optional Velocity logs do
not turn a successful run into a failure.

Coverage remains intentionally limited:

- `simple`: one existing placeholder JUnit test, plus a checked CLI greeting.
- `simple-weather`: two local-fixture parser/formatter tests. Live Yahoo weather
  retrieval is not exercised.
- `simple-webapp`: servlet compilation and nonempty WAR packaging; no deployed
  server or HTTP request test.
- `simple-parent`: the same two weather fixture tests in a Maven reactor, plus
  nonempty webapp WAR packaging.
- `parent`: builds the four originally enabled command/model/weather/persistence
  modules; no runtime or persistence integration tests. Its dormant webapp
  module is not newly enabled by this restoration.

Thus the suite executes five JUnit cases, including the simple placeholder;
this is not five independently tested applications. The historical application
frameworks/dependencies are retained, not modernized into a production stack.
