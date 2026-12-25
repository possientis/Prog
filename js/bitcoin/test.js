// Run with ./run.sh test.js (Rhino on the JVM with bitcoinj).

function check(condition, message) {
  if (!condition) throw new Error(message);
}

// import some stuff
var bcj = org.bitcoinj;
var ECKey = bcj.core.ECKey;


// Use testnet parameters; the active test never starts network connections.
var params  = bcj.params.TestNet3Params.get();

// Most basic operation: make a key and print its address for to the screen
var key = new ECKey();

// conversion to address will be different, depending on whether we are on 
// testing network or real network.

var address = key.toAddress(params);
check(address.getParameters().equals(params), "Expected a testnet address");
check(new bcj.core.Address(params, address.toString()).equals(address),
      "Address text must round-trip");
print(address);


// Keys record their creation time. Java getFoo()/setFoo() style methods 
// can be treated as js properties:
check(Number(key.creationTimeSeconds) > 0, "Expected a key creation timestamp");
print(key.creationTimeSeconds);
key.creationTimeSeconds = 0;
check(Number(key.creationTimeSeconds) === 0, "Java bean property assignment failed");
print(key.creationTimeSeconds);


// The default logging output format when using JDK logging is a bit verbose 
// (two lines per log entry!), so let's fix that here to be a bit more compact.
bcj.utils.BriefLogFormatter.init();
// Register the bitcoinj context explicitly on this JavaScript thread.
var context = new bcj.core.Context(params);


// Set up network-related objects, but do not start the peer group.
var PeerGroup = bcj.core.PeerGroup;
print("Creating peer group ...");
var pg = new PeerGroup(params);

var DnsDiscovery = bcj.net.discovery.DnsDiscovery;
print("Creating discovery object ...");
var discovery = new DnsDiscovery(params);

print("Adding discovery object to peer group ...");
pg.addPeerDiscovery(discovery);
check(pg.getConnectedPeers().isEmpty(), "Offline peer group must have no connections");

// removing code which relying on being online

/*
print("Starting peer group ...");
pg.start();

// Wait until we have at least three peers.
print("Waiting for some peers");
pg.waitForPeers(3).get();
print("Connected to: " + pg.connectedPeers);


// Let's print out their subVer (sort of like an http user agent). 
// connectedPeers is a Java collection which can be treated like a 
// Javascript array. Nashorn implements a small extension to 
// Javascript to make iteration easier, the "for each" construct:
print("Retrieving connected peers collection");
var connectedPeers = pg.connectedPeers;

for each (var peer in connectedPeers)
  print(peer.peerVersionMessage.subVer);

//  /Satoshi:0.11.2/
//  /Satoshi:0.11.2/
//  /Satoshi:0.11.0/


// Of course we can do it the old-fashioned way:
for(var i = 0; i  < connectedPeers.length; ++i){
  print("Chain height for " + connectedPeers[i] + " is " + 
          connectedPeers[i].bestHeight);
}

// or slightly more modern is:
connectedPeers.forEach(function(peer) {
  // The get() call forces the program to wait for the ping.
  // Peers are pinged in the background and the ping times averaged.
  // If we don't wait here, we may not get a realistic ping time back
  // as program just started (????)
  peer.ping().get();
  print("Ping time for " + peer + " is " + peer.lastPingTime);
});


// Nashorn, unlike V8, is thread safe (because it runs on the JVM). 
// And bitcoinj is a threaded library. This means you can freely 
// run code in parallel and mix and match concurrent constructs to 
// use your preferred style. Above we used blocking code. This is 
// convenient in scripts and so on, but sometimes we want to keep 
// the main thread free. Let's do the same thing but in an async style:

var futures = [];
connectedPeers.forEach(function(peer) {
  var future = peer.ping();
  futures.push(future);
  
  // a 'future' is sometimes called a promise. this construct says: 
  // run the closure on the 'user thread' when the future completes. 
  // we can get the result using future.get() which won't block 
  // because we know it's now ready.
  // the user thread is a thread that sits around waiting for closures 
  // to be given to it and then runs them in sequence. so by specifying 
  // user_thread here we know the closure cannot run in parallel. we 
  // could ask the closure to run on other threads too, if we wanted, 
  // e.g. the javafx ui thread if making a gui app.
  
  future.addListener(function() {
    var pingTime = future.get();
    print("Async callback ping time for " + peer + " is " + pingTime);
  }, bcj.utils.Threading.USER_THREAD);
});

// Just wait for all the pings here by calling get again ...
futures.forEach(function(f) { f.get(); });

*/

print("Done!");
 


















